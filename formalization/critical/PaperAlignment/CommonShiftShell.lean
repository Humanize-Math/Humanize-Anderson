import PaperAlignment.CommonRecenterBound

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped ContinuousMap FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonShiftShellFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open Decay Decay.MatrixLine Trajectory.FirstContact.Contact
open Alarm.OffBall.Collar
variable {Ξ : Type} [MeasurableSpace Ξ]

variable {H c : ℝ}

private theorem changed_slope {A U δ : ℝ} (hd : 0 < δ) (hA : 0 ≤ A) (hβ : 0 < β)
    (hu : 0 ≤ U) : ∃ κ : ℝ, 0 < κ ∧ 4*A*κ ≤ min β 1 ∧ (A*κ)^2*U ≤ δ/2 := by
  let c := min β 1 / (4*A+1)
  let d := Real.sqrt (δ/(2*(A^2*U+1)))
  let κ := min c d
  have hc : 0 < c := by unfold c; positivity
  have hs : 0 < d := by unfold d; positivity
  have hk : 0 < κ := lt_min hc hs
  have he : κ*(4*A+1) ≤ min β 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_left c d)
  have hl := pow_le_pow_left₀ hk.le (min_le_right c d) 2
  rw [show d^2 = δ/(2*(A^2*U+1)) from Real.sq_sqrt (by positivity)] at hl
  have hm := (le_div_iff₀ (by positivity)).mp hl
  exact ⟨κ,hk,by linarith only [he,hk],by nlinarith only [hm,sq_nonneg κ]⟩

theorem changed_localize (hd : 0 < β) (hB : 0 ≤ B) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
        (y : Contact (Space Ω) β) (p : Reference y) (ω : Space Ω)
        (ha : y.a = matrixHeat G hG) (ht : y.S = w^2),
        Prepared (y.b.V ω) w B → (p.changed.medium hG ω ha ht).Localize κ := by
  obtain ⟨A,hA,hg⟩ := shell_gauge
  obtain ⟨b,M,hb,hM,he⟩ := Decay.matrix_cost
  obtain ⟨κ,hκ,h₁,h₂⟩ := changed_slope (half_pos hd) hA hb (by positivity : 0 ≤ 6+B+M)
  refine ⟨κ,hκ,?_⟩
  intro w hw hu hπ G hG y p ω ha ht hv z R u ε heps
  let k := A*κ/w
  let ψ := shell z w κ R
  let v := p.changed.medium hG ω ha ht
  have hψ : Decay.Gauge ψ k := hg z hw hκ.le R
  have hh : 4*k*w ≤ min b 1 := by
    rw [show 4*k*w = 4*A*κ by unfold k; field_simp; ring]
    exact h₁
  have hid := Decay.kinetic hG hψ.smooth hψ.nonneg hψ.jet
  have href : y.b.ref.D = (matrixKinetic G hG).D := y.principal.trans (by rw [ha,matrixKinetic_eq_heat])
  rw [← href] at hid
  have hc : Error (y.b.A ω) ψ (6*k^2+k^2*B) :=
    hid.add (hv hψ (hh.trans (min_le_right _ _))) (y.b.symm ω) (y.b.apply ω)
  have hl : Cost (p.heat.L y.s) ψ (k^2*M) := by
    rw [← y.corr_eq p.heat,ht]
    exact he p.cube hw hu hπ hψ (hh.trans (min_le_left _ _))
  have hs (x v : UnitTorusL2) :
      ⟪p.heat.L y.s x,v⟫_ℂ = ⟪x,p.heat.L y.s v⟫_ℂ := p.heat.sym_L y.s _ _
  have herr : Error (Local.op (matrixHeat G hG) (ham v) (w^2)) ψ (β/2/2/w^2) := by
    have hh₀ : ham v = p.changed.b.A ω := p.changed.principal_eq hG ha ω
    have h₀ : matrixHeat G hG = p.changed.a := ha.symm
    have h₁' : w^2 = p.changed.S := ht.symm
    rw [hh₀,h₀,h₁',p.changed.local_operator]
    change Error (y.a.screened y.s (p.changedSample.A ω)) ψ _
    rw [p.changed_eq]
    apply (hc.add hl hs (p.heat.screened_apply y.s (y.b.A ω))).mono
    rw [show 6*k^2+k^2*B+k^2*M = ((A*κ)^2*(6+B+M))/w^2 by unfold k; ring,←h₁']
    exact div_le_div_of_nonneg_right h₂ (sq_nonneg _)
  exact Decay.ritz _ (half_pos hd) v.step.pos (shell_smooth z hw κ R)
    (fun x hx => shell_zero z hw hu hκ.le R x (lt_of_not_ge (fun hh =>
      hx (Metric.mem_closedBall.mpr hh)))) v.step.symm v.step.lower herr heps

end Comparison
end Critical.Shield.Reset
