import Critical.AlarmMaskCompact
import Critical.AlarmPulseChart
import FixedMass.RareMarkedReality
import FixedMass.RareMarkedFreeRemainder

/-! A fixed relative heat time on each expanding chart. The
back-projected Euclidean heat of the weak limit is a strong
approximation in the original torus norm. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Window

theorem heat_lift (b : Window) {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ)
    {u : UnitTorusL2} (hu : unitTorusL2Conjugation u = u) :
    letI : Fact (0 < b.L) := ⟨b.lpos⟩
    terminalSmoothing γ s hγ.le hs u = b.view.adjoint
      (centeredTorusOperator (rareTorusRealHeat (L := b.L)
        (γ*(b.L^2*s)) (by positivity)) (b.view u)) := by
  letI : Fact (0 < b.L) := ⟨b.lpos⟩
  let S := terminalSmoothing γ s hγ.le hs
  have hS : unitTorusL2Conjugation (S u) = S u := by
    unfold S
    rw [terminalSmoothing_conjugation_commutes hγ hs,hu]
  have hc : S (torusTranslationIsometry (-b.z) u) =
      torusTranslationIsometry (-b.z) (S u) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    unfold S
    rw [terminalSmoothing_repr,Stay.repr_shift,Stay.repr_shift,terminalSmoothing_repr,← mul_assoc]
  have he : centeredTorusOperator (rareTorusRealHeat (L := b.L)
        (γ*(b.L^2*s)) (by positivity)) (b.view u) = b.view (S u) := by
    change rareCenteredSmoothing b.L (γ*(b.L^2*s)) _ _ = _
    rw [← rareCenteredRealize_transport_terminalSmoothing b.L hγ.le hs,
      view,chart_apply,chart_apply,rareCenteredUnitRealification_apply_realize b.L _ _
        (shift_real _ hu),rareTransportOperator_apply,hc]
    rfl
  rw [he]
  exact (chart_exact b.z b.L hS).symm

variable {w : ℕ → Window} {s : ℕ → ℝ} {σ γ : ℝ} {u : ℕ → UnitTorusL2}

theorem heat_compact (hper : Tendsto (fun n => (w n).L) atTop atTop)
    (hs : ∀ n, 0 < s n) (hp : 0 < σ) (hγ : 0 < γ)
    (ht : Tendsto (fun n => s n/(w n).t) atTop (𝓝 σ))
    (hr : ∀ n, unitTorusL2Conjugation (u n) = u n)
    {C : ℝ} (hb : ∀ n, ‖u n‖ ≤ C)
    (hw : ∀ k, Tendsto (fun n => ⟪k,(w n).view (u n)⟫_ℝ) atTop (𝓝 ⟪k,f⟫_ℝ))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᶠ n in atTop, (∫ y in (Metric.closedBall 0 R)ᶜ,
      ((w n).view (u n) y)^2) < ε^2) :
    Tendsto (fun n => terminalSmoothing γ (s n) hγ.le (hs n) (u n) -
      (w n).view.adjoint (rareEuclideanHeatAtTime (γ*σ) f)) atTop (𝓝 0) := by
  let L n := (w n).L
  let hL : ∀ n, Fact (0 < L n) := fun n => ⟨(w n).lpos⟩
  have hc' (n) : 0 < γ*(L n ^ 2 * s n) :=
    mul_pos hγ (mul_pos (sq_pos_of_pos (w n).lpos) (hs n))
  have hh : Tendsto (fun n => γ*(L n ^ 2 * s n)) atTop (𝓝 (γ*σ)) := by
    refine (ht.const_mul γ).congr' (.of_forall fun n => ?_)
    rw [div_eq_mul_inv,← (w n).inv_sq,inv_inv,mul_comm (s n)]
  have hn (n) : ‖(w n).view (u n)‖ ≤ C :=
    (@chart_le (w n).z (L n) (hL n) _).trans (hb n)
  have h := tendsto_rareCenteredHeat_strong_of_tight_weak L _ hL hc' (mul_pos hγ hp) hper hh
    (fun n => (w n).view (u n)) f ((norm_nonneg _).trans (hb 0)) hn hw hc
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  simp only [sub_zero,rareEuclideanHeatAtTime,dif_pos (mul_pos hγ hp)]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h
  rw [(w n).heat_lift (hs n) hγ (hr n),← map_sub]
  exact (w n).lift_norm _

end Window
end Critical.Shield.Alarm

