module

public import PvsNpCertificates.Counting
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
Shannon's counting lower bound for Boolean circuits.

This is a classical, nonconstructive result (Shannon, 1949); nothing here is
new. A circuit is a straight-line program over the basis {AND, OR, NOT} with
fan-in at most two. The size `s` of a circuit is the total number of gates
in the program, where input gates and constant gates are counted as gates.
Fan-out is unbounded because a wire may be read by any number of later
gates. The output is the value of the last gate; a circuit with no gates is
given the output `false` by convention.

The main results bound the number of circuits of size `s` on `n` inputs and
conclude, by the pigeonhole principle, that some Boolean function of `n`
inputs is computed by no circuit of size at most `s` whenever
`(n + 2 + s + 2 * s ^ 2) ^ s < 2 ^ 2 ^ n`, in particular whenever `1 ≤ n` and
`4 * n * s ≤ 2 ^ n`.

The hard function is obtained by counting only. These statements say nothing
about any explicit function, about uniform computation, or about NP or P.
-/

@[expose] public section

namespace PvsNpCertificates

/-- A gate at position `i` of a straight-line program on `n` inputs. Its
arguments are wires with index below `i`. -/
inductive Gate (n i : ℕ) : Type
  /-- Read input variable `j`. -/
  | input (j : Fin n) : Gate n i
  /-- A Boolean constant. -/
  | const (b : Bool) : Gate n i
  /-- Negation of an earlier wire. -/
  | not (a : Fin i) : Gate n i
  /-- Conjunction of two earlier wires. -/
  | and (a b : Fin i) : Gate n i
  /-- Disjunction of two earlier wires. -/
  | or (a b : Fin i) : Gate n i

/-- The value of a gate, given the input and the values of the earlier
wires. -/
def Gate.eval {n i : ℕ} (g : Gate n i) (x : Fin n → Bool)
    (w : Fin i → Bool) : Bool :=
  match g with
  | .input j => x j
  | .const b => b
  | .not a => !(w a)
  | .and a b => w a && w b
  | .or a b => w a || w b

/-- Gates at position `i` correspond to a sum of finite types. -/
def Gate.equivSum (n i : ℕ) :
    Gate n i ≃ Fin n ⊕ Bool ⊕ Fin i ⊕ (Fin i × Fin i) ⊕ (Fin i × Fin i) where
  toFun
    | .input j => .inl j
    | .const b => .inr (.inl b)
    | .not a => .inr (.inr (.inl a))
    | .and a b => .inr (.inr (.inr (.inl (a, b))))
    | .or a b => .inr (.inr (.inr (.inr (a, b))))
  invFun
    | .inl j => .input j
    | .inr (.inl b) => .const b
    | .inr (.inr (.inl a)) => .not a
    | .inr (.inr (.inr (.inl (a, b)))) => .and a b
    | .inr (.inr (.inr (.inr (a, b)))) => .or a b
  left_inv g := by cases g <;> rfl
  right_inv t := by
    rcases t with j | b | a | ⟨a, b⟩ | ⟨a, b⟩ <;> rfl

instance (n i : ℕ) : Fintype (Gate n i) :=
  Fintype.ofEquiv _ (Gate.equivSum n i).symm

/-- There are exactly `n + 2 + i + 2 * i ^ 2` gates available at position
`i`. -/
theorem card_gate (n i : ℕ) :
    Fintype.card (Gate n i) = n + 2 + i + 2 * i ^ 2 := by
  rw [Fintype.card_congr (Gate.equivSum n i)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_prod]
  ring

/-- A Boolean circuit of size `s` on `n` inputs: a straight-line program of
`s` gates over {AND, OR, NOT}, gate `i` reading only wires below `i`. Input
and constant gates count towards `s`. -/
abbrev Circuit (n s : ℕ) : Type := (i : Fin s) → Gate n i

namespace Circuit

variable {n s : ℕ}

/-- The value carried by wire `i` of the circuit `c` on input `x`. -/
def wire (c : Circuit n s) (x : Fin n → Bool) (i : ℕ) (hi : i < s) : Bool :=
  (c ⟨i, hi⟩).eval x (fun a => wire c x a (a.isLt.trans hi))
termination_by i
decreasing_by exact a.isLt

/-- The output of a circuit: the value of its last gate, or `false` for the
circuit with no gates. -/
def eval (c : Circuit n s) (x : Fin n → Bool) : Bool :=
  if h : 0 < s then c.wire x (s - 1) (Nat.sub_one_lt_of_lt h) else false

/-- Appending a gate to a circuit. -/
def snoc (c : Circuit n s) (g : Gate n s) : Circuit n (s + 1) :=
  Fin.snoc (α := fun i : Fin (s + 1) => Gate n i) c g

theorem wire_snoc (c : Circuit n s) (g : Gate n s) (x : Fin n → Bool) :
    ∀ (i : ℕ) (hi : i < s),
      (c.snoc g).wire x i (Nat.lt_succ_of_lt hi) = c.wire x i hi := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rw [wire, wire]
    have hgate : c.snoc g ⟨i, Nat.lt_succ_of_lt hi⟩ = c ⟨i, hi⟩ :=
      Fin.snoc_castSucc (α := fun i : Fin (s + 1) => Gate n i) g c ⟨i, hi⟩
    rw [hgate]
    congr 1
    funext a
    exact ih a a.isLt (a.isLt.trans hi)

theorem eval_snoc (c : Circuit n s) (g : Gate n s) (x : Fin n → Bool) :
    (c.snoc g).eval x = g.eval x (fun a => c.wire x a a.isLt) := by
  have hgate : c.snoc g ⟨s, Nat.lt_succ_self s⟩ = g :=
    Fin.snoc_last (α := fun i : Fin (s + 1) => Gate n i) g c
  rw [eval, dite_eq_left (Nat.succ_pos s)]
  simp only [Nat.add_sub_cancel]
  rw [wire, hgate]
  congr 1
  funext a
  exact wire_snoc c g x a a.isLt

end Circuit

/-- `f` is computed by some circuit of size exactly `s`. -/
def ComputedBySize (n s : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ c : Circuit n s, c.eval = f

/-- `f` is computed by some circuit of size at most `s`. -/
def ComputedBySizeLE (n s : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ t, t ≤ s ∧ ComputedBySize n t f

/-! ### Sanity checks -/

/-- A single input gate computes the corresponding projection. -/
theorem computedBySize_projection (n : ℕ) (j : Fin n) :
    ComputedBySize n 1 (fun x => x j) := by
  refine ⟨fun _ => .input j, ?_⟩
  funext x
  simp [Circuit.eval, Circuit.wire, Gate.eval]

/-- A single constant gate computes the corresponding constant function. -/
theorem computedBySize_const (n : ℕ) (b : Bool) :
    ComputedBySize n 1 (fun _ => b) := by
  refine ⟨fun _ => .const b, ?_⟩
  funext x
  simp [Circuit.eval, Circuit.wire, Gate.eval]

/-- The conjunction of two inputs is computed with three gates: two input
gates and one AND gate. -/
theorem computedBySize_and (n : ℕ) (j k : Fin n) :
    ComputedBySize n 3 (fun x => x j && x k) := by
  let c0 : Circuit n 0 := fun i => i.elim0
  let c1 : Circuit n 1 := c0.snoc (.input j)
  let c2 : Circuit n 2 := c1.snoc (.input k)
  refine ⟨c2.snoc (.and ⟨0, by omega⟩ ⟨1, by omega⟩), ?_⟩
  funext x
  have h0 : c2.wire x 0 (by omega) = x j := by
    change (c1.snoc (.input k)).wire x 0 _ = x j
    rw [Circuit.wire_snoc c1 _ x 0 (by omega)]
    have := Circuit.eval_snoc c0 (.input j) x
    simpa [Circuit.eval, Gate.eval] using this
  have h1 : c2.wire x 1 (by omega) = x k := by
    have := Circuit.eval_snoc c1 (.input k) x
    simpa [Circuit.eval, Gate.eval] using this
  rw [Circuit.eval_snoc]
  simp [Gate.eval, h0, h1]

/-- Size is monotone: a function computed with `s` gates is computed with
`s + 1` gates. -/
theorem ComputedBySize.succ {n s : ℕ} {f : (Fin n → Bool) → Bool}
    (h : ComputedBySize n s f) : ComputedBySize n (s + 1) f := by
  obtain ⟨c, rfl⟩ := h
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine ⟨c.snoc (.const false), ?_⟩
    funext x
    rw [Circuit.eval_snoc]
    simp [Gate.eval, Circuit.eval]
  · refine ⟨c.snoc (.and ⟨s - 1, Nat.sub_one_lt_of_lt hs⟩
      ⟨s - 1, Nat.sub_one_lt_of_lt hs⟩), ?_⟩
    funext x
    rw [Circuit.eval_snoc]
    simp [Gate.eval, Circuit.eval, hs]

theorem ComputedBySize.mono {n s t : ℕ} {f : (Fin n → Bool) → Bool}
    (h : ComputedBySize n s f) (hst : s ≤ t) : ComputedBySize n t f := by
  induction hst with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- Being computed with at most `s` gates is the same as being computed with
exactly `s` gates. -/
theorem computedBySizeLE_iff {n s : ℕ} {f : (Fin n → Bool) → Bool} :
    ComputedBySizeLE n s f ↔ ComputedBySize n s f :=
  ⟨fun ⟨_, hts, h⟩ => h.mono hts, fun h => ⟨s, le_rfl, h⟩⟩

/-! ### Counting circuits -/

/-- The explicit bound on the number of circuits of size `s` on `n`
inputs. -/
def circuitCountBound (n s : ℕ) : ℕ := (n + 2 + s + 2 * s ^ 2) ^ s

/-- The exact number of circuits of size `s` on `n` inputs. -/
theorem card_circuit (n s : ℕ) :
    Fintype.card (Circuit n s) =
      ∏ i : Fin s, (n + 2 + (i : ℕ) + 2 * (i : ℕ) ^ 2) := by
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ => card_gate n i

/-- There are at most `(n + 2 + s + 2 * s ^ 2) ^ s` circuits of size `s` on
`n` inputs. -/
theorem card_circuit_le (n s : ℕ) :
    Fintype.card (Circuit n s) ≤ circuitCountBound n s := by
  rw [card_circuit, circuitCountBound]
  have h := Finset.prod_le_pow_card (Finset.univ : Finset (Fin s))
    (fun i : Fin s => n + 2 + (i : ℕ) + 2 * (i : ℕ) ^ 2)
    (n + 2 + s + 2 * s ^ 2) (by
      intro i _
      have hi : (i : ℕ) ≤ s := i.isLt.le
      have hsq : (i : ℕ) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hi 2
      omega)
  simpa using h

/-! ### Shannon's lower bound -/

/-- Counting form: if there are fewer than `2 ^ 2 ^ n` circuits of size `s`
on `n` inputs, some Boolean function of `n` inputs has no circuit of size
`s`. -/
theorem exists_not_computedBySize_of_card_lt (n s : ℕ)
    (h : Fintype.card (Circuit n s) < 2 ^ 2 ^ n) :
    ∃ f : (Fin n → Bool) → Bool, ¬ ComputedBySize n s f := by
  obtain ⟨f, hf⟩ := exists_undescribed_function n (Fintype.card (Circuit n s))
    (fun d => ((Fintype.equivFin (Circuit n s)).symm d).eval) h
  refine ⟨f, ?_⟩
  rintro ⟨c, hc⟩
  exact hf (Fintype.equivFin (Circuit n s) c) (by simpa using hc)

/-- Shannon's counting lower bound: if `(n + 2 + s + 2 * s ^ 2) ^ s` is less
than `2 ^ 2 ^ n`, some Boolean function of `n` inputs is computed by no
circuit of size at most `s`. -/
theorem shannon_lower_bound (n s : ℕ)
    (h : circuitCountBound n s < 2 ^ 2 ^ n) :
    ∃ f : (Fin n → Bool) → Bool, ¬ ComputedBySizeLE n s f := by
  obtain ⟨f, hf⟩ := exists_not_computedBySize_of_card_lt n s
    (lt_of_le_of_lt (card_circuit_le n s) h)
  exact ⟨f, fun hle => hf (computedBySizeLE_iff.mp hle)⟩

/-- The counting bound holds whenever `1 ≤ n` and `4 * n * s ≤ 2 ^ n`. -/
theorem circuitCountBound_lt (n s : ℕ) (hn : 1 ≤ n)
    (hs : 4 * n * s ≤ 2 ^ n) : circuitCountBound n s < 2 ^ 2 ^ n := by
  rw [circuitCountBound]
  rcases Nat.eq_zero_or_pos s with rfl | hspos
  · simp
  · have hN : 0 < 2 ^ n := Nat.two_pow_pos n
    have h4n : 4 * n ≤ 2 ^ n := le_trans (by nlinarith) hs
    have h4s : 4 * s ≤ 2 ^ n := le_trans (by nlinarith) hs
    have hbase : n + 2 + s + 2 * s ^ 2 ≤ (2 ^ n) ^ 2 := by nlinarith
    calc (n + 2 + s + 2 * s ^ 2) ^ s
        ≤ ((2 ^ n) ^ 2) ^ s := Nat.pow_le_pow_left hbase s
      _ = 2 ^ (2 * n * s) := by rw [← pow_mul, ← pow_mul]; ring_nf
      _ < 2 ^ 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

/-- Shannon's lower bound in closed form: for `n ≥ 1`, some Boolean function
of `n` inputs is computed by no circuit with at most `2 ^ n / (4 * n)`
gates. -/
theorem shannon_lower_bound_closed (n s : ℕ) (hn : 1 ≤ n)
    (hs : 4 * n * s ≤ 2 ^ n) :
    ∃ f : (Fin n → Bool) → Bool, ¬ ComputedBySizeLE n s f :=
  shannon_lower_bound n s (circuitCountBound_lt n s hn hs)

/-- For every `n ≥ 1`, some Boolean function of `n` inputs needs more than
`2 ^ n / (4 * n)` gates. -/
theorem exists_function_requiring_size (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : (Fin n → Bool) → Bool, ∀ s, ComputedBySizeLE n s f →
      2 ^ n / (4 * n) < s := by
  obtain ⟨f, hf⟩ := shannon_lower_bound_closed n (2 ^ n / (4 * n)) hn
    (Nat.mul_div_le (2 ^ n) (4 * n))
  refine ⟨f, fun s hsf => ?_⟩
  by_contra hle
  obtain ⟨t, hts, ht⟩ := hsf
  exact hf ⟨t, hts.trans (Nat.le_of_not_lt hle), ht⟩

/-! ### Explicit instances -/

/-- Some Boolean function of 6 inputs has no circuit with at most 8 gates.
Here `8` is the largest size certified by `circuitCountBound` at `n = 6`. -/
theorem exists_six_input_function_requiring_nine_gates :
    ∃ f : (Fin 6 → Bool) → Bool, ¬ ComputedBySizeLE 6 8 f :=
  shannon_lower_bound 6 8 (by norm_num [circuitCountBound])

/-- Some Boolean function of 10 inputs has no circuit with at most 75
gates. -/
theorem exists_ten_input_function_requiring_76_gates :
    ∃ f : (Fin 10 → Bool) → Bool, ¬ ComputedBySizeLE 10 75 f :=
  by
  refine shannon_lower_bound 10 75 ?_
  have hbase : circuitCountBound 10 75 = 11337 * (11337 ^ 2) ^ 37 := by
    have hval : 10 + 2 + 75 + 2 * 75 ^ 2 = 11337 := by norm_num
    rw [circuitCountBound, hval, ← pow_mul, ← pow_succ']
  have hsq : (11337 : ℕ) ^ 2 < 2 ^ 27 := by norm_num
  have hpow : ((11337 : ℕ) ^ 2) ^ 37 < (2 ^ 27) ^ 37 :=
    Nat.pow_lt_pow_left hsq (by norm_num)
  have hlin : (11337 : ℕ) ≤ 2 ^ 14 := by norm_num
  have hmerge : (2 : ℕ) ^ 14 * (2 ^ 27) ^ 37 = 2 ^ (14 + 27 * 37) := by
    rw [← pow_mul, ← pow_add]
  have hexp : (2 : ℕ) ^ 14 * (2 ^ 27) ^ 37 ≤ 2 ^ 2 ^ 10 :=
    have hmono : ∀ a b : ℕ, a ≤ b → (2 : ℕ) ^ a ≤ 2 ^ b :=
      fun _ _ hab => Nat.pow_le_pow_right (by norm_num) hab
    hmerge.le.trans (hmono (14 + 27 * 37) (2 ^ 10) (by norm_num))
  rw [hbase]
  calc 11337 * (11337 ^ 2) ^ 37
      ≤ 2 ^ 14 * (11337 ^ 2) ^ 37 := Nat.mul_le_mul_right _ hlin
    _ < 2 ^ 14 * (2 ^ 27) ^ 37 := Nat.mul_lt_mul_of_pos_left hpow (by norm_num)
    _ ≤ 2 ^ 2 ^ 10 := hexp

#print axioms card_gate
#print axioms card_circuit
#print axioms card_circuit_le
#print axioms computedBySize_projection
#print axioms computedBySize_const
#print axioms computedBySize_and
#print axioms ComputedBySize.succ
#print axioms ComputedBySize.mono
#print axioms computedBySizeLE_iff
#print axioms exists_not_computedBySize_of_card_lt
#print axioms shannon_lower_bound
#print axioms circuitCountBound_lt
#print axioms shannon_lower_bound_closed
#print axioms exists_function_requiring_size
#print axioms exists_six_input_function_requiring_nine_gates
#print axioms exists_ten_input_function_requiring_76_gates

end PvsNpCertificates
