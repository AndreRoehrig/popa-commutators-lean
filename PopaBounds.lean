module

public import C85.ExactError

/-!
Pointwise statements for Popa's question. The inputs below are feasible pairs.
No quantitative construction for small errors is needed for these implications.
-/
@[expose] public section
noncomputable section
namespace C85
open Filter Topology Optim.Commutators

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [Nontrivial H]

/-- Any feasible pair gives a pair with the prescribed error and unit first norm.
Popa's lower bound still applies to the second norm. -/
theorem popa_normalized (D X : H →L[ℂ] H) {ε : ℝ} (he : 0 < ε) (hl : ε < 1)
    (h : ‖D.comp X - X.comp D - ContinuousLinearMap.id ℂ H‖ ≤ ε) :
    ∃ S T : H →L[ℂ] H, ‖S‖ = 1 ∧ ‖S.comp T - T.comp S - ContinuousLinearMap.id ℂ H‖ = ε ∧
      Real.log (1 / ε) / 2 ≤ ‖T‖ ∧ ‖T‖ ≤ ‖D‖ * ‖X‖ := by
  obtain ⟨S,T,hs,ht,hu⟩ := exact_error_of_le D X hl h
  exact ⟨S,T,hs,ht,by simpa only [hs,one_mul] using popa S T he hl ht.le,hu⟩

/-- The elementary bound uses only the triangle inequality and submultiplicativity. -/
theorem elementary_cost {ε : ℝ}
    (hf : ∃ D X : Op H, ‖D * X - X * D - 1‖ ≤ ε) :
    (1 - ε) / 2 ≤ m_H H ε := by
  obtain ⟨D,X,hd⟩ := hf
  unfold m_H
  refine le_csInf ?_ ?_
  · exact ⟨_,D,X,hd,rfl⟩
  rintro _ ⟨S,T,h,rfl⟩
  unfold Optim.Commutators.commutator at h
  have h1 := norm_sub_norm_le (1 : Op H) (S * T - T * S)
  rw [norm_one,norm_sub_rev (1 : Op H) (S * T - T * S)] at h1
  linarith [norm_sub_le (S*T) (T*S), norm_mul_le S T, norm_mul_le T S]

/-- For every tolerance between 1/2 and 1, scale any fixed pair feasible at 1/2. -/
theorem near_one_bounds (D X : Op H) (h : ‖D * X - X * D - 1‖ ≤ 1 / 2)
    {ε : ℝ} (he : 1 / 2 ≤ ε) (hl : ε < 1) :
    (1 - ε) / 2 ≤ m_H H ε ∧ m_H H ε ≤ 2 * (‖D‖ * ‖X‖) * (1 - ε) := by
  let t := 2 * (1 - ε)
  have ht : 0 ≤ t := by unfold t; linarith
  have ht' : t ≤ 1 := by unfold t; linarith
  let Z := D * X - X * D - 1
  have hz : ‖Z‖ ≤ 1 / 2 := h
  have hscaled : ‖((t : ℂ) • D) * X - X * ((t : ℂ) • D) - 1‖ ≤ ε := by
    have hid : ((t : ℂ) • D) * X - X * ((t : ℂ) • D) - 1 =
        (t : ℂ) • Z - ((1-t : ℝ) : ℂ) • (1 : Op H) := by
      unfold Z
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Complex.ofReal_sub,
        Complex.ofReal_one, sub_smul, one_smul, smul_sub, smul_sub]
      abel
    rw [hid]
    refine (norm_sub_le ..).trans ?_
    rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg ht,abs_of_nonneg (sub_nonneg.mpr ht'),norm_one]
    have hm := mul_le_mul_of_nonneg_left hz ht
    unfold t at *
    linarith
  refine ⟨elementary_cost ⟨_,_,hscaled⟩,?_⟩
  have hb : m_H H ε ≤ ‖(t : ℂ) • D‖ * ‖X‖ := by
    unfold m_H
    refine csInf_le ?_ ?_
    · refine ⟨0,?_⟩
      rintro _ ⟨S,T,_,rfl⟩
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · exact ⟨_,_,hscaled,rfl⟩
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht] at hb
  exact hb.trans_eq (by unfold t; ring)

/-- In particular a positive uniform lower bound on the whole interval is impossible. -/
theorem cost_tends_to_zero (D X : Op H) (h : ‖D * X - X * D - 1‖ ≤ 1 / 2) :
    Tendsto (m_H H) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[<] 1, ε < 1 := self_mem_nhdsWithin
  have hbig : ∀ᶠ ε : ℝ in 𝓝[<] 1, 1 / 2 < ε :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1:ℝ)/2 < 1))
  have hb := (hbig.and hsmall).mono fun _ he => near_one_bounds D X h he.1.le he.2
  have ht : Tendsto (fun ε : ℝ => 2 * (‖D‖ * ‖X‖) * (1 - ε)) (𝓝[<] 1) (𝓝 0) := by
    have ht' : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[<] 1) (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub nhdsWithin_le_nhds
    simpa using ht'.const_mul (2 * (‖D‖ * ‖X‖))
  refine squeeze_zero' ?_ (hb.mono fun _ h => h.2) ht
  filter_upwards [hb,hsmall] with ε hh he
  exact (half_pos (sub_pos.mpr he)).le.trans hh.1

end C85
