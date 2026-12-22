import PaperAlignment.ShapeDriftScarce
import Critical.TransitArcGreenTrue

noncomputable section
namespace Critical.Shield.Spatial.Deep
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance driftGreenDeepFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance driftGreenDeepProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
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
theorem SegmentScarceAt.local_columns (h : SegmentScarceAt ζ₀ W₀ φ ψ m L B J K) (hb : β ≤ 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ M : ℝ in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
      a.i.length = M → Method.AdmissibleRecord W₀ (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m L B J a → Face a t j →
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
  intro tₛ htₛ a j t hM ha hf hp hn
  subst M
  obtain ⟨G,hG,h⟩ := record_channel ha hf ht
  obtain ⟨E,hE,hp',he⟩ := hrare htₛ rfl ha hf hp hn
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


namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance driftGreenTrueFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room


variable (h : s.Room w)
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}

variable [StandardBorelSpace Ω] [Nonempty Ω]
theorem segment_true_columns (hc : Spatial.Deep.SegmentScarceAt ζ₀ W φ ψ m 2 B J T) (hb : β ≤ 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ M : ℝ in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {A : ℝ} {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input} (h : s.Room w)
      (v : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B (-w.1)) {j : ℕ} {R t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
      -w.1 = M → A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ → t < -β*(-w.1) →
      AdmissibleRecord W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m 2 B J (v.sample w.2.1) →
      Inward (v.sample w.2.1) P R T → Through (s.rolling (-w.1) w.2.1) P t R →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-8*(ζ₀.val*M)) ∧
        ∀ z ∉ E, ColumnTest (h.contact hj ht) z s.startTime (Real.exp t) D := by
  obtain ⟨D,hD,hh⟩ := hc.local_columns hb
  refine ⟨D,hD,?_⟩
  filter_upwards [hh] with M hm tₛ htₛ A s w h v j R t hj ht hM hl he hy ha hi hp
  obtain ⟨hf,hu,hτ⟩ := h.matched_physical v hl he hj ht hy
  have hs := ((s.through v w.2.1 hl he hy).mp hp).near
    (by linarith only [hi.large]) hi.gap hf
  have hm' : (v.sample w.2.1).i.length = M := (record_length v.pos w.2.1).trans hM
  obtain ⟨E,hE,hp',hv⟩ := hm htₛ hm' ha hf (hi.reliable.2 j hf.bound hs.1) hs
  obtain ⟨E',hE',hu',hv'⟩ := h.true_fibres j hE
  refine ⟨E',hE',hu'.trans hp',?_⟩
  intro z hz
  obtain ⟨u,hu₀,he'⟩ := hv' z hz
  have he'' : (h.contact hj ht).b.A z = ((v.sample w.2.1).pre j).A u := by
    rw [hu,he']
    rfl
  rw [← hτ]
  intro F hF ha y r Q ρ hp hr
  exact hv u hu₀ h.cube (h.contact hj ht) z rfl (h.true_arc_time hj ht) he'' hF ha hp hr

end Room
end Gauge
end Critical.Shield.Method.Vary

end
