import Mathlib

open scoped BigOperators

abbrev NadlerJumpLetter (m : ℕ) := ↥(Finset.Icc (-(m : ℤ)) (m : ℤ))
abbrev NadlerClassicalPattern := Σ k : ℕ, Equiv.Perm (Fin k)

def nadlerJump {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) : ℤ :=
  if h : i.val + 1 < n then ((p ⟨i.val + 1, h⟩).val : ℤ) - (p i).val else 0

def nadlerBounded {n : ℕ} (m : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, -(m : ℤ) ≤ nadlerJump p i ∧ nadlerJump p i ≤ (m : ℤ)

def nadlerOccurs {n : ℕ} (p : Equiv.Perm (Fin n)) (τ : NadlerClassicalPattern) : Prop :=
  ∃ positions : Fin τ.1 → Fin n, StrictMono positions ∧
    ∀ i j, p (positions i) < p (positions j) ↔ τ.2 i < τ.2 j

def nadlerPermutations (m n : ℕ) (forbidden : List NadlerClassicalPattern) :=
  {p : Equiv.Perm (Fin n) // nadlerBounded m p ∧ ∀ τ ∈ forbidden, ¬ nadlerOccurs p τ}

def nadlerEncode {m n : ℕ} (p : Equiv.Perm (Fin n)) (bounded : nadlerBounded m p) :
    Fin n → NadlerJumpLetter m :=
  fun value => ⟨nadlerJump p (p.symm value), Finset.mem_Icc.mpr (bounded (p.symm value))⟩

/-- Recognize the successor codes and count them with finite-state suffix counts.
The last inequality bounds the charge for binary arithmetic through length n. -/
def nadlerFiniteStateEnumeration (m : ℕ) (forbidden : List NadlerClassicalPattern) : Prop :=
  ∃ (State : Type) (states : Fintype State) (start : State)
    (step : State → NadlerJumpLetter m → State) (accept : State → Bool)
    (suffixCount : ℕ → State → ℕ),
    (∀ n, ∃ encoding : nadlerPermutations m n forbidden ≃
        {w : List (NadlerJumpLetter m) // w.length = n ∧ accept (w.foldl step start) = true},
      ∀ p, (encoding p).val = List.ofFn (nadlerEncode p.val p.property.1)) ∧
    (∀ q, suffixCount 0 q = if accept q then 1 else 0) ∧
    (∀ t q, suffixCount (t + 1) q = ∑ a, suffixCount t (step q a)) ∧
    (∀ n, suffixCount n start = Nat.card (nadlerPermutations m n forbidden)) ∧
    (∀ t q, suffixCount t q < 2 ^ ((2 * m + 1).log2.succ * t + 1)) ∧
    (∃ coefficient : ℕ, ∀ n,
      (n + 1) * (@Fintype.card State states) * (2 * m + 1) * ((2 * m + 1).log2.succ * n + 1) ≤
        coefficient * (n + 1) ^ 2)

def wishpool_target_prop : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (τ : NadlerClassicalPattern), 0 < τ.1 →
    nadlerFiniteStateEnumeration m [τ]
