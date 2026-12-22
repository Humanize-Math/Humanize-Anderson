import Critical.TransitMomentNear
import Critical.MeterRegularAllowed

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitMomentRulesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Alarm.OffBall Shot.Backheat
open Trajectory (direction LocalRay Rules)
variable [StandardBorelSpace Ω] [Nonempty Ω]

def Shot.Early {y : ℝ} (p : s.Shot y) (h : s.Room w) (v : State) (f n : ℕ) : Prop :=
  ∃ D : ℝ, D ≤ Real.exp (-A/9) ∧
    (p.RawList h v f n D ∨
      (∀ {J R : ℝ}, s.SiteAlarms J R → w ∈ Plate β J A → y ≤ -β*A →
        s.BeforeShot w y (2*R) → h.LateCells (s.grid.firstFace y) (Real.exp ((12/5)*y)) →
        p.StripMotions h v (Shot.Rate (direction v) A D y)))

structure ReadControl (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R A : ℝ) (f n : ℕ) : Prop where
  beta : β ≤ 1/100000000
  site : ∀ s : Gauge W φ m B A, s.SiteAlarms J R
  moment : ∀ {s : Gauge W φ m B A} {w : Input} {y : ℝ} (p : s.Shot y) (h : s.Room w)
    {v : State}, w ∈ Plate β J A → -A/100 ≤ y → y ≤ -β*A →
    s.BeforeShot w y (2*R) → (∀ᶠ u in 𝓝 w, s.Room u) →
    h.LateCells (s.grid.firstFace y) (Real.exp ((12/5)*y)) →
    h.Exclusion (s.grid.firstFace y) (crudePrice m) →
    ‖direction v‖ ≤ Real.exp (8*A) → ‖kinetic v‖ ≤ A^2 →
    p.Early h v f n → p.Weighted h v
  ray : ∀ {s : Gauge W φ m B A} {w : Input} {y : ℝ} (p : s.Shot y) {v : State} {V : ℝ},
    (∀ᶠ u in 𝓝 w, s.Room u) → A ≤ -w.1 → p.Checked w (direction v) V →
    LocalRay (s.view y) w (direction v) V

theorem read_control (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (hc : Clipping W φ (scatterPrice m+10) B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    {b : ℝ} (hb : 0 < b) (hw : heatWidth W φ m B hb K ≤ m.C)
    (hl : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hclip : Clipping W φ (crudePrice m+2) (B/2)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧ ∀ f : ℕ, 2 ≤ f → ∀ᶠ A in atTop,
      ReadControl W φ m B J R A f n := by
  have H := late_activation_sharp W φ m hB d hT hh hδ hu hg
  have ht := (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually H
  filter_upwards [late_strips W φ m hB d hc hT hh hδ hu hb hw hl hg,ht] with R h₁ h₂
  filter_upwards [h₁,h₂] with J h₁ h₂
  obtain ⟨n,hn,h₁⟩ := h₁
  refine ⟨n,hn,?_⟩
  intro f hf
  filter_upwards [h₁ f hf,h₂,thermal_estimate W φ m hu hclip,account W φ m B,
    checked W φ m hclip] with A he hr hprice ha hv
  have site : ∀ s : Gauge W φ m B A, s.SiteAlarms J R := by
    intro s w y p h hP hx hW hy
    exact hr s p h hP hx hW (h.before_cells hy)
  refine ⟨hu,site,?_,?_⟩
  · intro s w y p h v hP hx hy hs hW hlate hh' h₀ hk hearly
    obtain ⟨D,hD,hd⟩ := hearly
    have H := he s p h hP hx (by linarith only [hy,mul_pos q.beta s.pos]) hs hW hlate
    apply hprice p h hP.1 hx hy hW hh' hk hD
    rcases hd with hd | hd
    · exact H p h₀ hd
    exact hd (site s) hP hy hs hlate
  intro s w y p v V hW hw hp
  exact p.local_ray hW ((hv p hW.self_of_nhds hw hp).balanced (ha s) hW)

end Gauge
end Critical.Shield.Method.Vary
