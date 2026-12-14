module

public import C85.Catalogue
public import PopaBounds

public section
open Filter Topology
universe u
namespace Popa

/-- For prescribed error, the logarithm of the optimal cost divided by the
logarithm of the logarithm of the reciprocal error tends to one. -/
theorem exponent (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (hH : ¬ Module.Finite ℂ H) :
    Tendsto (fun ε : ℝ =>
      Real.log (sInf {r : ℝ | ∃ S T : H →L[ℂ] H,
        ‖S.comp T - T.comp S - ContinuousLinearMap.id ℂ H‖ = ε ∧ r = ‖S‖ * ‖T‖}) /
        Real.log (Real.log (1 / ε))) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  exact C85.popa_exponent H hH

/-- The error threshold works for all H in the given universe. The first operator
has norm one and the second beats any fixed multiple of any higher log power. -/
theorem uniform_witnesses (δ c : ℝ) (hδ : 0 < δ) (hc : 0 < c) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
        ¬ Module.Finite ℂ H → ∃ S T : H →L[ℂ] H,
          ‖S‖ = 1 ∧ ‖S.comp T - T.comp S - ContinuousLinearMap.id ℂ H‖ = ε ∧
          Real.log (1 / ε) / 2 ≤ ‖T‖ ∧ ‖T‖ < c * Real.log (1 / ε) ^ (1 + δ) := by
  exact C85.popa_power_sharp.{u} δ c hδ hc

/-- The norm product can be made smaller than any positive multiple of any
inverse power at all sufficiently small prescribed errors. This includes power two. -/
theorem inverse_powers (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
        ¬ Module.Finite ℂ H → ∃ S T : H →L[ℂ] H,
          ‖S.comp T - T.comp S - ContinuousLinearMap.id ℂ H‖ = ε ∧
          ‖S‖ * ‖T‖ < c * (1 / ε) ^ a := by
  exact C85.beats_inverse_power.{u} ha hc

/-- At each tolerance, replacing equality by an upper bound leaves the infimum
unchanged. No minimizing pair is assumed. -/
theorem equal_costs (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (hH : ¬ Module.Finite ℂ H) (ε : ℝ) (he : 0 < ε) (hl : ε < 1) :
    sInf {r : ℝ | ∃ S T : H →L[ℂ] H,
        ‖S.comp T - T.comp S - ContinuousLinearMap.id ℂ H‖ = ε ∧ r = ‖S‖ * ‖T‖} =
    sInf {r : ℝ | ∃ S T : H →L[ℂ] H,
        ‖S.comp T - T.comp S - ContinuousLinearMap.id ℂ H‖ ≤ ε ∧ r = ‖S‖ * ‖T‖} := by
  exact C85.exactCost_eq hH he hl

/-- The exact level set is nonempty, and Popa's lower bound holds for every
pair on it. In particular the infimum in the limit is strictly positive. -/
theorem feasible_and_lower (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (hH : ¬ Module.Finite ℂ H) (ε : ℝ) (he : 0 < ε) (hl : ε < 1) :
    (∃ S T : H →L[ℂ] H, ‖S.comp T - T.comp S - ContinuousLinearMap.id ℂ H‖ = ε) ∧
    ∀ S T : H →L[ℂ] H, ‖S.comp T - T.comp S - ContinuousLinearMap.id ℂ H‖ = ε →
      Real.log (1 / ε) / 2 ≤ ‖S‖ * ‖T‖ := by
  have : Nontrivial H := not_subsingleton_iff_nontrivial.mp
    (fun h => hH (by have := h; infer_instance))
  obtain ⟨D, X, hd⟩ := C85.feasible hH he
  obtain ⟨S, T, _, ht, _⟩ := C85.exact_error_of_le D X hl hd
  exact ⟨⟨S, T, ht⟩, fun A B hab => C85.popa A B he hl hab.le⟩

/-- At the other end, the prescribed-error cost is comparable to one minus
the error, with an upper constant for the given space. -/
theorem near_one (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (hH : ¬ Module.Finite ℂ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 1 / 2 ≤ ε → ε < 1 →
      let cost := sInf {r : ℝ | ∃ S T : H →L[ℂ] H,
        ‖S.comp T - T.comp S - ContinuousLinearMap.id ℂ H‖ = ε ∧ r = ‖S‖ * ‖T‖}
      (1 - ε) / 2 ≤ cost ∧ cost ≤ C * (1 - ε) := by
  have : Nontrivial H := not_subsingleton_iff_nontrivial.mp
    (fun h => hH (by have := h; infer_instance))
  obtain ⟨D, X, hd⟩ := C85.feasible hH (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨2 * (‖D‖ * ‖X‖) + 1, by positivity, ?_⟩
  intro ε he hl
  change (1 - ε) / 2 ≤ C85.exactCost H ε ∧
    C85.exactCost H ε ≤ (2 * (‖D‖ * ‖X‖) + 1) * (1 - ε)
  rw [C85.exactCost_eq hH (by linarith) hl]
  obtain ⟨hlo, hup⟩ := C85.near_one_bounds D X hd he hl
  exact ⟨hlo, hup.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))⟩

end Popa
