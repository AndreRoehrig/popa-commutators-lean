module

public import C85.ExactError
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Sharpness of Popa's logarithmic exponent. A positive multiple of any fixed
higher logarithmic power fails as a lower bound at every sufficiently small
prescribed error. The threshold is uniform over Hilbert spaces.
-/
@[expose] public section
noncomputable section
namespace C85
universe u
open Filter Topology Real Optim.Commutators

/-- A strict gap between exponents absorbs arbitrary fixed multiplicative constants. -/
private theorem compare_logs {p q : ℝ} (hp : p < q) (a b : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, a + p * log (log (1/ε)) < b + q * log (log (1/ε)) := by
  have htop : Tendsto (fun ε : ℝ => log (log (1/ε))) (𝓝[>] 0) atTop :=
    tendsto_log_atTop.comp log_top
  filter_upwards [htop.eventually (eventually_gt_atTop ((a-b)/(q-p)))] with ε he
  rw [div_lt_iff₀ (sub_pos.mpr hp)] at he
  linarith

private theorem small_errors :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1 :=
  (show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and
    (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))

/-- The cost is below every positive multiple of every log power p > 1, even with
one factor normalized and the error required to equal ε. -/
theorem power_witness {p c : ℝ} (hp : 1 < p) (hc : 0 < c) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      ¬Module.Finite ℂ H → ∃ S T : H →L[ℂ] H,
        ‖S‖ = 1 ∧ ‖S.comp T - T.comp S - ContinuousLinearMap.id ℂ H‖ = ε ∧
        log (1/ε) / 2 ≤ ‖T‖ ∧ ‖T‖ < c * log (1/ε) ^ p := by
  obtain ⟨K,hK,hgap⟩ := matching_order hp
  obtain ⟨B,hb⟩ := uniform_log_bound K hK
  filter_upwards [small_errors,hb,compare_logs hgap B (log c)] with ε he hw hcmp
  obtain ⟨R,hR,hlog,h⟩ := hw
  have hl := log_pos ((one_lt_div he.1).mpr he.2)
  have hr : R < c * log (1/ε) ^ p := by
    apply (log_lt_log_iff hR (mul_pos hc (rpow_pos_of_pos hl p))).mp
    rw [log_mul hc.ne' (rpow_pos_of_pos hl p).ne',log_rpow hl]
    exact hlog.trans_lt hcmp
  intro H _ _ _ hH
  have : Nontrivial H := not_subsingleton_iff_nontrivial.mp
    (fun h => hH (by have := h; infer_instance))
  obtain ⟨D,X,hd,hx⟩ := h H hH
  obtain ⟨S,T,hs,ht,hcost⟩ := exact_error_of_le D X he.2 hd
  refine ⟨S,T,hs,ht,?_,hcost.trans_lt (hx.trans_lt hr)⟩
  simpa only [hs,one_mul] using popa S T he.1 he.2 ht.le

/-- Operator statement with ordinary quantifiers. The threshold precedes H and
the error, and neither the catalogue infimum nor a limsup appears here. -/
theorem popa_power_sharp (δ c : ℝ) (hδ : 0 < δ) (hc : 0 < c) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
        ¬Module.Finite ℂ H → ∃ S T : H →L[ℂ] H,
          ‖S‖ = 1 ∧ ‖S.comp T - T.comp S - ContinuousLinearMap.id ℂ H‖ = ε ∧
          log (1/ε) / 2 ≤ ‖T‖ ∧ ‖T‖ < c * log (1/ε) ^ (1 + δ) := by
  have h := small_errors.and (power_witness.{u} (lt_add_of_pos_right 1 hδ) hc)
  obtain ⟨ε₀,h0,hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  exact ⟨ε₀,h0,(hsub ⟨h0,le_rfl⟩).1.2,fun ε he hl => (hsub ⟨he,hl⟩).2⟩

/-- No bound of the form c ε^(-a), a > 0, can hold at small exact errors.
The case a = 2 is the test proposed in Popa's Remark 2.9(1). -/
theorem beats_inverse_power {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      ¬Module.Finite ℂ H → ∃ S T : H →L[ℂ] H,
        ‖S.comp T - T.comp S - ContinuousLinearMap.id ℂ H‖ = ε ∧
        ‖S‖ * ‖T‖ < c * (1/ε) ^ a := by
  have hinv : Tendsto (fun ε : ℝ => 1/ε) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have hpow := hinv.eventually ((isLittleO_log_rpow_rpow_atTop 2 ha).bound hc)
  filter_upwards [small_errors,hpow,power_witness (by norm_num : (1:ℝ) < 2) one_pos]
    with ε he hle hw
  intro H _ _ _ hH
  obtain ⟨S,T,hs,ht,_,hu⟩ := hw H hH
  refine ⟨S,T,ht,?_⟩
  rw [hs,one_mul]
  rw [one_mul] at hu
  have hx : 0 < 1/ε := div_pos one_pos he.1
  have hl := log_pos ((one_lt_div he.1).mpr he.2)
  apply hu.trans_le
  simpa only [Real.norm_of_nonneg (rpow_pos_of_pos hl 2).le,
    Real.norm_of_nonneg (rpow_pos_of_pos hx a).le] using hle

open Asymptotics
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The strict improvement over each fixed higher power in little-o notation. -/
theorem cost_isLittleO (hH : ¬ Module.Finite ℂ H) {p : ℝ} (hp : 1 < p) :
    m_H H =o[𝓝[>] (0 : ℝ)] (fun ε => log (1/ε) ^ p) := by
  apply isLittleO_iff.mpr
  intro c hc
  filter_upwards [small_errors,power_witness hp hc] with ε he hw
  obtain ⟨S,T,hs,ht,_,hu⟩ := hw H hH
  have hl := log_pos ((one_lt_div he.1).mpr he.2)
  have hm : 0 ≤ m_H H ε := (half_pos hl).le.trans (popa_inf hH he.1 he.2)
  have hsInf : m_H H ε ≤ ‖S‖ * ‖T‖ := by
    unfold m_H
    refine csInf_le ?_ ?_
    · refine ⟨0,?_⟩
      rintro _ ⟨D,X,_,rfl⟩
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · exact ⟨S,T,ht.le,rfl⟩
  rw [hs,one_mul] at hsInf
  rw [Real.norm_of_nonneg hm,Real.norm_of_nonneg (rpow_pos_of_pos hl p).le]
  exact hsInf.trans hu.le

/-- Every exponent strictly below one fails, even with an arbitrary constant. -/
theorem no_smaller_power (hH : ¬ Module.Finite ℂ H) {p : ℝ} (hp : p < 1) :
    ¬ (m_H H =O[𝓝[>] (0 : ℝ)] (fun ε => log (1/ε) ^ p)) := by
  intro h
  obtain ⟨c,hc,hbound⟩ := isBigO_iff'.mp h
  obtain ⟨ε,he,hu,hcmp⟩ := (small_errors.and
    (hbound.and (compare_logs hp (log c) (-log 2)))).exists
  have hl := log_pos ((one_lt_div he.1).mpr he.2)
  have hlow := popa_inf hH he.1 he.2
  have hr := rpow_pos_of_pos hl p
  have hm := (half_pos hl).trans_le hlow
  rw [Real.norm_of_nonneg hm.le,Real.norm_of_nonneg hr.le] at hu
  have hlog := log_le_log (half_pos hl) (hlow.trans hu)
  rw [log_div hl.ne' (by norm_num),log_mul hc.ne' hr.ne',log_rpow hl] at hlog
  linarith

/-- The equivalent catalogue definition as an infimum of admissible powers.
There is no assertion here that the infimum itself is an admissible power. -/
theorem admissible_infimum (hH : ¬ Module.Finite ℂ H) :
    sInf {p : ℝ | 0 ≤ p ∧ m_H H =O[𝓝[>] (0 : ℝ)] (fun ε => log (1/ε) ^ p)} = 1 := by
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ?_ ?_ ?_
  · exact ⟨2,by norm_num,(cost_isLittleO hH (by norm_num : (1:ℝ) < 2)).isBigO⟩
  · rintro p ⟨_,h⟩
    exact le_of_not_gt (fun hp => no_smaller_power hH hp h)
  · intro w hw
    obtain ⟨p,hp,hpw⟩ := exists_between hw
    exact ⟨p,⟨zero_le_one.trans hp.le,(cost_isLittleO hH hp).isBigO⟩,hpw⟩

end C85
