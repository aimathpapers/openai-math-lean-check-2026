/-
Written by the checking session (not part of the repository under test).

What OpenAI's `vp_ne_vnp : IsVP ≠ IsVNP` says, unpacked.

`IsVP ≠ IsVNP` is an inequality of predicates on families. Below:
* `vp_subset_vnp`: every VP family is a VNP family (empty witness set). So the inequality can only
  hold by a VNP family that is not in VP.
* `exists_vnp_not_vp`: there is a family `p` (variables `Fin n × Bool` at index `n`) with
  `IsVNP p ∧ ¬ IsVP p` — Valiant's VP ≠ VNP, over every field.
-/
import OAI.Computability.VPVNP.ClassSeparation

namespace G9Vp

open OAI.Computability.VPVNP.Valiant.Project MvPolynomial

variable {F : Type*} [Field F]

lemma computes_rename {σ τ : Type*} (f : σ → τ) {s : ℕ} {p : MvPolynomial σ F}
    (h : Computes s p) : Computes s (rename f p) := by
  obtain ⟨v, hout, hgates⟩ := h
  have hav : ∀ (k : ℕ) (x : MvPolynomial σ F),
      ((∃ j : σ, X j = x) ∨ (∃ a : F, C a = x) ∨ ∃ j : Fin s, j.val < k ∧ v j = x) →
      ((∃ j : τ, X j = rename f x) ∨ (∃ a : F, C a = rename f x) ∨
        ∃ j : Fin s, j.val < k ∧ rename f (v j) = rename f x) := by
    intro k x hx
    rcases hx with ⟨j, rfl⟩ | ⟨a, rfl⟩ | ⟨j, hj, rfl⟩
    · exact Or.inl ⟨f j, by simp⟩
    · exact Or.inr (Or.inl ⟨a, by simp⟩)
    · exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
  refine ⟨fun i => rename f (v i), hav s p hout, fun i => ?_⟩
  obtain ⟨a, b, ha, hb, hop⟩ := hgates i
  refine ⟨rename f a, rename f b, hav _ a ha, hav _ b hb, ?_⟩
  rcases hop with h | h | h <;> simp [h]

theorem vp_subset_vnp {σ : ℕ → Type} [∀ n, Fintype (σ n)] (p : Family F σ) (h : IsVP p) :
    IsVNP p := by
  obtain ⟨hpf, s, hs, hc⟩ := h
  refine ⟨hpf, fun _ => Empty, fun _ => inferInstance, fun n => rename Sum.inl (p n),
    ⟨0, 0, 0, fun n _ => by simp⟩, ⟨⟨?_, ?_⟩, s, hs, fun n => computes_rename _ (hc n)⟩, fun n => ?_⟩
  · obtain ⟨A, d, N, hA⟩ := hpf.1
    exact ⟨A, d, N, fun n hn => by simpa using hA n hn⟩
  · obtain ⟨A, d, N, hA⟩ := hpf.2
    exact ⟨A, d, N, fun n hn => (totalDegree_rename_le _ _).trans (hA n hn)⟩
  · rw [Fintype.sum_unique]
    simp [MvPolynomial.bind₁_rename, Function.comp_def]

theorem exists_vnp_not_vp (F : Type*) [Field F] :
    ∃ p : Family F (fun n => Fin n × Bool), IsVNP p ∧ ¬ IsVP p := by
  by_contra h
  push Not at h
  apply OAI.Computability.VPVNP.Standalone.vp_ne_vnp F
  funext p
  exact propext ⟨vp_subset_vnp p, h p⟩

end G9Vp

/--
info: 'G9Vp.exists_vnp_not_vp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms G9Vp.exists_vnp_not_vp
