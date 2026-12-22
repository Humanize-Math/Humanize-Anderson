import Critical.SpatialTotalFourth
import Critical.TransitArcGreenTop
noncomputable section
namespace Critical.Shield.Spatial.Deep
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance arcGreenDeepFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcGreenDeepProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ : ℝ} {ζ₀ : Depth}



open Method.Vary.Gauge.Board.Green Method.Vary.Gauge

/-- The good event is chosen before the contact, the ball center and all
input directions. The moment cost depends on the window, not the full depth. -/
theorem ScarceAt.local_columns (h : ScarceAt ζ₀ W₀ φ m L B J K) (hb : β ≤ 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ M : ℝ in atTop, ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
      a.i.length = M → Method.AdmissibleRecord W₀ φ q m L B J a → Face a t j →
      Method.priorSafe a P j → Method.nearCap a P (K*a.i.variance)
        (coupling a.i.strength a.i.ε) j t →
      ∃ E, MeasurableSet E ∧ (Method.supply P).real E ≤ Real.exp (-8*(ζ₀.val*M)) ∧
        ∀ z ∉ E, ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
          (b : Contact (ℕ → Ω) β) (z' : ℕ → Ω),
          b.a = matrixHeat G hG → b.S = Real.exp t^2 → b.b.A z' = (a.pre j).A z →
          ∀ {F : ℝ}, 1 ≤ F → a.τ ≤ (Real.exp t/F^8)^2 →
          ∀ {y : UnitTorus} {R : ℝ} {Q : UnitTorusOperator} {ρ : Critical.Collar.Radius},
            Critical.Collar.Plateau Q ρ (Metric.ball y R) → R ≤ Real.exp t/F^8 →
            ColumnPrice b Q z' F D := by
  obtain ⟨ξ,A,hξ,hA,htop⟩ := response_top (Ω:=Ω) (Space Ω) q.beta
  obtain ⟨γ,hγ,hh⟩ := h
  obtain ⟨o,ho⟩ := optics_at (Space Ω) q.beta hγ
  obtain ⟨p⟩ := threshold o q ξ
  obtain ⟨H,hs⟩ := hh _ _ _ _ (div_pos o.hk (by norm_num : (0:ℝ) < 6))
    o.hγ ho p.positive p.unit p.large
  let D := max (2*Method.Vary.Gauge.Board.Green.responseCost β) (64*pulsePrice o q ξ A H 0)
  refine ⟨D,(mul_nonneg (by norm_num) (Method.Vary.Gauge.Board.Green.responseCost_nonneg β)).trans (le_max_left _ _),?_⟩
  filter_upwards [hs,modest o q ξ H,face_large q.beta] with M hrare hm ht
  intro a j t hM ha hf hp hn
  subst M
  obtain ⟨G,hG,h⟩ := record_channel ha hf ht
  obtain ⟨E,hE,hp',he⟩ := hrare rfl ha hf hp hn
  refine ⟨E,hE,hp',?_⟩
  intro z hz G' hG' b z' hs' hw he' F hF hτ y R Q ρ hQ hR x
  have hw' := Real.exp_pos t
  have h₁ := h.small.shrink hw' (by linarith only [hw'])
  have ht := htop h₁ hG' (S:=a.pre j) (y:=z) b z' x hs' hw he'
  have hu : b.S ≤ 1 := hw.trans_le (pow_le_one₀ hw'.le h₁.unit)
  refine ⟨(bounded_force b z' x hw' hw hu).trans
    (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),?_⟩
  rw [hw]
  exact (h.local_column p (record_micro ha) hm hξ.le hA (he z hz) hF hb hτ ht hQ hR).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity)) (sq_nonneg _))

end Critical.Shield.Spatial.Deep
