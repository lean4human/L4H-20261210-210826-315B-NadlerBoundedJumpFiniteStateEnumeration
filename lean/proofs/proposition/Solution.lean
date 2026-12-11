-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.Nadler.NadlerFiniteState

open scoped BigOperators

/-- The upstream private lookup lemma, expressed using the public lookup and the
    definitional representation of the tabulated rows. -/
private theorem nadlerLookupTabulate {α : Type} (M : WordTracks.Machine α)
    (f : M.State → ℕ) (q : M.State) :
    WordTracks.lookup M (Finset.univ.map
      ⟨fun x => (x, f x), fun _ _ h => congrArg Prod.fst h⟩) q = f q := by
  rw [WordTracks.lookup, Finset.sum_filter, Finset.sum_map]
  change (∑ x : M.State, if x = q then f x else 0) = f q
  simp

theorem nadlerFiniteStateCounting (m : ℕ) (forbidden : List NadlerClassicalPattern) :
    nadlerFiniteStateEnumeration m forbidden := by
  let machine := Nadler.automaton m forbidden
  refine ⟨machine.State, machine.states, machine.start, machine.step, machine.accept,
    fun t q => WordTracks.lookup machine (WordTracks.table machine t) q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨Nadler.acceptedWordsEquiv m n forbidden, ?_⟩
    intro p
    rfl
  · intro q
    simp only [WordTracks.table]
    exact nadlerLookupTabulate machine (fun s => if machine.accept s then 1 else 0) q
  · intro t q
    simp only [WordTracks.table]
    exact nadlerLookupTabulate machine
      (fun s => ∑ a : NadlerJumpLetter m,
        WordTracks.lookup machine (WordTracks.table machine t) (machine.step s a)) q
  · exact Nadler.count_eq m forbidden
  · exact Nadler.table_binary_bound m forbidden
  · let alphabetSize := 2 * m + 1
    let stateCount := @Fintype.card machine.State machine.states
    let bitsPerLetter := alphabetSize.log2.succ
    refine ⟨stateCount * alphabetSize * (bitsPerLetter + 1), ?_⟩
    intro n
    change (n + 1) * stateCount * alphabetSize * (bitsPerLetter * n + 1) ≤
      stateCount * alphabetSize * (bitsPerLetter + 1) * (n + 1) ^ 2
    have width : bitsPerLetter * n + 1 ≤ (bitsPerLetter + 1) * (n + 1) := by
      calc
        bitsPerLetter * n + 1 ≤ bitsPerLetter * (n + 1) + (n + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_succ _)) (Nat.succ_pos _)
        _ = _ := by ring
    calc
      _ ≤ (n + 1) * stateCount * alphabetSize * ((bitsPerLetter + 1) * (n + 1)) :=
        Nat.mul_le_mul_left _ width
      _ = _ := by ring

theorem wishpool_solution : wishpool_target_prop :=
  fun m _ τ _ => nadlerFiniteStateCounting m [τ]

theorem nadlerIncreasingPatternCounting (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    nadlerFiniteStateEnumeration m [⟨k, Equiv.refl (Fin k)⟩] :=
  wishpool_solution m hm ⟨k, Equiv.refl (Fin k)⟩ hk
