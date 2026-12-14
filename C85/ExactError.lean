module

public import C85.Limit
public import Mathlib.Topology.Order.IntermediateValue

/-!
Popa, Remark 2.9(1), asks about the actual norm of the error.
The catalogue instead allows an error *at most* ε. Shrinking the second
factor continuously lets us prescribe the error without increasing the cost.
-/

@[expose] public section
noncomputable section
namespace C85
open Filter Topology Optim.Commutators
local notation "br" => Optim.Commutators.commutator

/-- The intermediate value argument only uses a unital normed complex algebra. -/
theorem exact_error_of_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A]
    (D X : A) {ε : ℝ} (hε : ε < 1) (he : ‖br D X - 1‖ ≤ ε) :
    ∃ S T : A, ‖S‖ = 1 ∧ ‖br S T - 1‖ = ε ∧ ‖T‖ ≤ ‖D‖ * ‖X‖ := by
  obtain ⟨S,Y,hs,hb,hy⟩ := normalize_pair D X hε he
  let f (t : ℝ) := ‖(t : ℂ) • br S Y - 1‖
  have hc : Continuous f := by unfold f; fun_prop
  have h1 : f 1 ≤ ε := by simpa [f,hb] using he
  have h0 : ε ≤ f 0 := by simpa [f] using hε.le
  obtain ⟨t,⟨ht0,ht1⟩,ht⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    (show ε ∈ Set.Icc (f 1) (f 0) from ⟨h1,h0⟩)
  refine ⟨S,(t : ℂ) • Y,hs,?_,?_⟩
  · rw [Optim.Commutators.commutator,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,
      ← smul_sub]
    exact ht
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht0,← hy]
    exact mul_le_of_le_one_left (norm_nonneg _) ht1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- In particular the infimum defining the catalogue quantity is over a nonempty
set at every positive tolerance, even away from the limiting regime. -/
theorem feasible (hH : ¬ Module.Finite ℂ H) {ε : ℝ} (he : 0 < ε) :
    ∃ D X : Op H, ‖br D X - 1‖ ≤ ε := by
  obtain ⟨_,hb⟩ := uniform_log_bound 1 le_rfl
  have he' : ∀ᶠ η : ℝ in 𝓝[>] 0, η < ε := nhdsWithin_le_nhds (Iio_mem_nhds he)
  obtain ⟨η,⟨_,_,_,h⟩,hη⟩ := (hb.and he').exists
  obtain ⟨D,X,hd,_⟩ := h H hH
  exact ⟨D,X,hd.trans hη.le⟩

/-- Cost on the exact error level set, with no scaling convention imposed. -/
def exactCost (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] (ε : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ S T : Op H, ‖br S T - 1‖ = ε ∧ r = ‖S‖ * ‖T‖}

/-- Equality of infima does not assume the existence of an optimizing pair. -/
theorem exactCost_eq (hH : ¬ Module.Finite ℂ H) {ε : ℝ} (he : 0 < ε) (hl : ε < 1) :
    exactCost H ε = m_H H ε := by
  have : Nontrivial H := not_subsingleton_iff_nontrivial.mp
    (fun h => hH (by have := h; infer_instance))
  let E := {r : ℝ | ∃ S T : Op H, ‖br S T - 1‖ = ε ∧ r = ‖S‖ * ‖T‖}
  let F := {r : ℝ | ∃ D X : Op H, ‖br D X - 1‖ ≤ ε ∧ r = ‖D‖ * ‖X‖}
  have hsub : E ⊆ F := by
    rintro _ ⟨S,T,h,rfl⟩
    exact ⟨S,T,h.le,rfl⟩
  have hf : BddBelow F := by
    refine ⟨0,?_⟩
    rintro _ ⟨D,X,_,rfl⟩
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  obtain ⟨D,X,hx⟩ := feasible hH he
  obtain ⟨S,T,_,ht,_⟩ := exact_error_of_le D X hl hx
  have hE : E.Nonempty := ⟨_,S,T,ht,rfl⟩
  change sInf E = sInf F
  refine le_antisymm (le_csInf (hE.mono hsub) ?_) (csInf_le_csInf hf hE hsub)
  rintro _ ⟨d,x,h,rfl⟩
  obtain ⟨s,t,hs,het,hcost⟩ := exact_error_of_le d x hl h
  have hp : ‖s‖ * ‖t‖ ∈ E := ⟨s,t,het,rfl⟩
  exact (csInf_le (hf.mono hsub) hp).trans (by rwa [hs,one_mul])

/-- Popa's estimate holds for the infimum at each individual tolerance. -/
theorem popa_inf (hH : ¬ Module.Finite ℂ H) {ε : ℝ} (he : 0 < ε) (hl : ε < 1) :
    Real.log (1 / ε) / 2 ≤ m_H H ε := by
  have : Nontrivial H := not_subsingleton_iff_nontrivial.mp
    (fun h => hH (by have := h; infer_instance))
  obtain ⟨D,X,hx⟩ := feasible hH he
  unfold m_H
  refine le_csInf ?_ ?_
  · exact ⟨_,D,X,hx,rfl⟩
  rintro _ ⟨S,T,h,rfl⟩
  exact popa S T he hl h

/-- The ordinary exponent limit with the equality constraint in Remark 2.9(1). -/
theorem exact_error_limit (hH : ¬ Module.Finite ℂ H) :
    Tendsto (fun ε : ℝ => Real.log (exactCost H ε) / Real.log (Real.log (1 / ε)))
      (𝓝[>] 0) (𝓝 1) := by
  refine (exponent_limit hH).congr' ?_
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hlt : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [hpos,hlt] with ε he hl
  rw [exactCost_eq hH he hl]

end C85
