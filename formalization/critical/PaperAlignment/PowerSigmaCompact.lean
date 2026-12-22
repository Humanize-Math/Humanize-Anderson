import PaperAlignment.PowerSigmaCross
import Critical.TransitArcGreenPhysical
import Critical.TransitArcGreenCompact

noncomputable section
namespace Critical.Shield.Spatial.Deep
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance arcGreenDeepFactRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcGreenDeepProbRatio : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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
theorem ScarceAt.local_columnsRatio (h : ScarceAt ζ₀ W₀ φ m L B J K) (hb : β ≤ 1) :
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
            ColumnPriceRatio b Q z' F D := by
  obtain ⟨ξ,A,hξ,hA,htop⟩ := response_topRatio (Ω:=Ω) (Space Ω) q.beta
  obtain ⟨γ,hγ,hh⟩ := h
  obtain ⟨o,ho⟩ := optics_at (Space Ω) q.beta hγ
  obtain ⟨p⟩ := threshold o q ξ
  obtain ⟨H,hs⟩ := hh _ _ _ _ (div_pos o.hk (by norm_num : (0:ℝ) < 6))
    o.hγ ho p.positive p.unit p.large
  let D := max (2*Method.Vary.Gauge.Board.Green.responseCostRatio β) (64*pulsePrice o q ξ A H 0)
  refine ⟨D,(mul_nonneg (by norm_num) (Method.Vary.Gauge.Board.Green.responseCost_nonnegRatio β)).trans (le_max_left _ _),?_⟩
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
  refine ⟨(bounded_forceRatio b z' x hw' hw hu).trans
    (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),?_⟩
  rw [hw]
  exact (h.local_column p (record_micro ha) hm hξ.le hA (he z hz) hF hb hτ ht hQ hR).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity)) (sq_nonneg _))

end Critical.Shield.Spatial.Deep


end

noncomputable section
namespace Critical.Shield.Method.Vary
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenTrueFactRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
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

def ColumnTestRatio (b : Contact (ℕ → Ω) β) (z : ℕ → Ω) (τ r D : ℝ) : Prop :=
  ∀ {F : ℝ}, 1 ≤ F → τ ≤ (r/F^8)^2 →
    ∀ {y : UnitTorus} {R : ℝ} {Q : UnitTorusOperator} {ρ : Critical.Collar.Radius},
      Critical.Collar.Plateau Q ρ (Metric.ball y R) → R ≤ r/F^8 →
      Board.Green.ColumnPriceRatio b Q z F D

theorem true_columnsRatio (hc : Spatial.Deep.ScarceAt ζ₀ W φ m 2 B J T) (hb : β ≤ 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ M : ℝ in atTop, ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      (v : Gauge W φ m B (-w.1)) {j : ℕ} {R t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
      -w.1 = M → A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ → t < -β*(-w.1) →
      AdmissibleRecord W φ q m 2 B J (v.sample w.2.1) →
      Inward (v.sample w.2.1) P R T → Through (s.rolling (-w.1) w.2.1) P t R →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-8*(ζ₀.val*M)) ∧
        ∀ z ∉ E, ColumnTestRatio (h.contact hj ht) z s.startTime (Real.exp t) D := by
  obtain ⟨D,hD,hh⟩ := hc.local_columnsRatio hb
  refine ⟨D,hD,?_⟩
  filter_upwards [hh] with M hm A s w h v j R t hj ht hM hl he hy ha hi hp
  obtain ⟨hf,hu,hτ⟩ := h.matched_physical v hl he hj ht hy
  have hs := ((s.through v w.2.1 hl he hy).mp hp).near
    (by linarith only [hi.large]) hi.gap hf
  have hm' : (v.sample w.2.1).i.length = M := (record_length v.pos w.2.1).trans hM
  obtain ⟨E,hE,hp',hv⟩ := hm hm' ha hf (hi.reliable.2 j hf.bound hs.1) hs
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

noncomputable section
namespace Critical.Shield.Method.Vary
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPhysicalColumnsFactRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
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


theorem physical_columnsRatio (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (hf : Family m)
    {ζ₀ : Spatial.Deep.Depth} (hc : Clipping W φ (64*ζ₀.val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ D : ℝ, 0 ≤ D ∧
      ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
        (_v : Gauge W φ m B (-w.1)) {j : ℕ} {t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
        A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ → t < -β*(-w.1) →
        Trajectory.Body.Safe β J (-w.1) w.2.1 →
        Through (s.rolling (-w.1) w.2.1) P t R →
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-8*(ζ₀.val*(-w.1))) ∧
          ∀ z ∉ E, ColumnTestRatio (h.contact hj ht) z s.startTime (Real.exp t) D := by
  obtain ⟨l,hsc,hin⟩ := ((Spatial.Deep.all_scarce W φ m 2 (by norm_num) hf hh hb hc hδ hu hT).and
    (all_inward W φ m 2 (by norm_num) hf hh hb hδ hu hT)).exists
  filter_upwards [hin] with R hr
  filter_upwards [hr] with J hJ
  obtain ⟨D,hD,h⟩ := true_columnsRatio (hsc J) (by linarith only [hu])
  obtain ⟨M,hd⟩ := eventually_atTop.mp (hJ.and h)
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_ge_atTop M] with A ha s w h v j t hj ht hl he hy hv hp
  obtain ⟨h₁,h₂⟩ := hd _ (ha.trans hl)
  have hv := v.valid hv
  have hi := h₁ _ (record_length v.pos w.2.1) hv
  exact h₂ h v hj ht rfl hl he hy hv hi hp

end Room
end Gauge
end Critical.Shield.Method.Vary


end

noncomputable section
namespace Critical.Shield.Method.Vary
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenStageFactRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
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


open Critical.Collar
open Board.Green
variable {k n : ℕ} {x : UnitTorus} {z z' : ℕ → Ω} {r a b F D₁ : ℝ}
local notation "PT" => UnitTorus × UnitTorus
local notation "costC" => Critical.Collar.loss heatCost
local notation "costK" => Real.sqrt (1+2*costC)

theorem green_stageRatio (hk : k ≤ s.grid.k) (hy : y ∈ s.grid.arc k) (hj : j ≤ k)
    (ht : ∀ i, j ≤ i → i < k → s.grid.t k ≤ A^n*s.grid.t (i+1))
    (ha : 0 < a) (hc : Critical.Collar.Profile.layouts.choose*a ≤ r) (hu : r ≤ 1)
    (hs : 14*r+Real.sqrt (s.grid.t k) ≤ A^2*Real.sqrt (s.grid.t k))
    (hR : 2*Real.pi*R < r) (hj' : s.grid.t j ≤ a^2)
    (hF : 1 ≤ F) (hD : 0 ≤ D₁)
    (hl : (F⁻¹)^20*(h.contact hk hy).S ≤ a^2) (ha' : a^2 ≤ (F⁻¹)^12*(h.contact hk hy).S)
    (hr : 16*r ≤ b/F^8) (hs' : s.startTime ≤ (b/F^8)^2)
    (he : h.Quiet k n x z')
    (hx : Critical.Collar.Exterior ((h.stage k).A (restore W z)) ((h.stage k).A (restore W z')) x R)
    (hz : ColumnTestRatio (h.contact hk hy) z s.startTime b D₁)
    (hz' : ColumnTestRatio (h.contact hk hy) z' s.startTime b D₁) (p : PT) :
    let c := h.contact hk hy
    ‖physicalHeatSmoothedKernel (ratioCold c) (c.field z - c.field z') p‖ ≤
      localFee D₁ * (F⁻¹)^4 / c.S^3 := by
  intro c
  have hd : 0 ≤ heatCost := by unfold heatCost; positivity
  have hd' : 0 ≤ costC := by unfold Critical.Collar.loss; positivity
  have h₀ := Critical.Collar.Profile.layouts.choose_spec
  have hr' := (mul_pos h₀.1 ha).trans_le hc
  obtain ⟨hq,L,hL,hk',⟨d⟩⟩ := h₀.2 ha hc x
  obtain ⟨Q,hQ,⟨hp⟩⟩ := ball_plateau x hr' hu
  have hF' := zero_lt_one.trans_le hF
  have he' : a^2 ≤ c.S := ha'.trans (mul_le_of_le_one_left c.positive.le
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hF)))
  have hg := Board.Green.boost_small c z' (sq_pos_of_pos ha) he'
  have hi := h.inside_stage hk hj ht hr' hu hs he
  have hm := allowance (h.stage j) (restore W z') h.cube (h.kinetic_stage j)
    ha (h.stage_prepared (hj.trans hk) ha hj' z') hd hL hk'
  obtain ⟨g,hs₀⟩ := d.inner_geometry hp hQ hd' hi ((h.stage k).symmetric (restore W z'))
    ((h.stage j).symmetric (restore W z')) (h.stage_speed (hj.trans hk) ha hj' (restore W z') _ hq)
    hm hg (hx.high hr' hu hR)
  exact Board.Green.local_differenceRatio c (z:=z) (z':=z') p g (by positivity) hQ (Real.sqrt_nonneg _)
    hg hs₀ hF' hD hl ha' (hz' hF hs' hp hr) (hz hF hs' hp hr)

end Room
end Gauge
end Critical.Shield.Method.Vary


end

noncomputable section
namespace Critical.Shield.Method.Vary
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenCompactFactRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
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


open Critical.Collar
open Board.Green
variable {k n : ℕ} {x : UnitTorus} {z z' : ℕ → Ω} {r a b F D₁ : ℝ}
local notation "PT" => UnitTorus × UnitTorus

variable [StandardBorelSpace Ω] {ρ : ℝ}

open Critical.Collar.Profile

theorem compact_kernelRatio (hk : k < s.grid.k) (hy : y ∈ s.grid.arc k)
    (hw : A ≤ -w.1) (hA : 16 ≤ A) (hl : layouts.choose ≤ A)
    (hπ : 2*Real.pi < A) (hd : 8*m.dependency ≤ A) (hφ : 8*m.d.φ.radius ≤ A)
    (hb : 0 < b) (hu : b ≤ 1) (ht : (h.contact hk.le hy).S = b^2)
    (hr : ρ + s.buffer ≤ b/A^12) (hτ : s.startTime ≤ (b/A^10)^2) (hD : 0 ≤ D₁)
    (x : UnitTorus) :
    let c := h.contact hk.le hy
    ∀ᵐ z ∂Board.insideRefresh W x ρ, h.Quiet k 24 x z.1 → h.Quiet k 24 x z.2 →
      ColumnTestRatio c z.1 s.startTime b D₁ → ColumnTestRatio c z.2 s.startTime b D₁ →
      ∀ p : PT, ‖physicalHeatSmoothedKernel (ratioCold c) (c.field z.1-c.field z.2) p‖ ≤
        localFee D₁ * (A⁻¹)^4 / b^6 := by
  intro c
  have ha : 1 ≤ A := by linarith only [hA]
  have hp := s.pos
  have h₀ := s.grid.pos k
  have hu₀ : s.grid.t k ≤ b^2 := (h.shot_before hk hy).trans_eq ht
  have ht' : b^2 ≤ 2*s.grid.t k := ht.ge.trans ((h.shot_after hk hy).trans
    ((s.grid.step k hk).2.trans (mul_le_mul_of_nonneg_right
      (by linarith only [q.setup.step,q.setup.small]) h₀.le)))
  obtain ⟨hl₁,hl₂,hl₃,hl₄,hl₅,hl₆,hl₇,hl₈,hl₉⟩ :=
    lengths hA hπ hl hb hu h₀ ht'
  obtain ⟨hr₁,hr₂,hr₃⟩ := scale_cover hA hb h₀ ht' hr
  have hk₀ : 0 < k := Nat.pos_of_ne_zero fun he => by
    have hg := hτ.trans_lt hl₉
    rw [he,s.grid.start] at hg
    exact lt_irrefl _ hg
  have hR : ρ + m.padding φ h.data.i s.grid 0 < b/A^10 :=
    (add_le_add_left (h.bare_inside hw) ρ).trans_lt hr₁
  have hm := h.stage_exterior (x:=x) (n:=24) hk.le hk₀ hR (coverRadius s ρ)
    (fun i hi => h.hidden_cover hw hd hφ (hi.trans hk) ρ)
    (fun i hi => hr₂ _ (Real.sqrt_le_sqrt (s.grid.increasing hi hk.le)))
    (fun i _ hf => hr₃ _ (finer ha hb (s.grid.pos _) hu₀ hf))
  obtain ⟨j,hj,hj',hc⟩ := short_stage hk.le hb hu₀ hτ
  filter_upwards [hm] with z hz h₁ h₂ h₃ h₄ p
  have he := h.green_stageRatio (b:=b) (F:=A) hk.le hy hj hc (by positivity) hl₁ hl₂ hl₃ hl₄ hj'
    ha hD (by rw [ht];exact hl₆.le) (by rw [ht];exact hl₇) hl₅ (hτ.trans hl₈) h₂ (hz h₁ h₂) h₃ h₄ p
  refine he.trans_eq ?_
  rw [ht,←pow_mul]

end Room
end Gauge
end Critical.Shield.Method.Vary


end

