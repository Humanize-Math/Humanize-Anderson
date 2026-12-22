import PaperAlignment.ShapeChordPath

/-! Any joint direction admits admissible nonzero increments and
observations with the reference matrix held fixed. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordChoiceOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 100000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

open Shield.Reset LinearFlow
local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1
local notation "t₀" => RealAxis.HeatSymbol.time (-y)
variable (h : (F.pinned r₀).Room w)
local notation "c₀" => h.contact p.bound p.arc


local notation "E₀" => h.safe (k₀)


theorem fixed_angular_path (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u) (v : Input) (l : ℝ) :
    ∃ (t : ℕ → ℝ) (r : ℕ → Shape),
      (∀ n, t n ≠ 0) ∧ Tendsto t atTop (𝓝 0) ∧ (∀ n, (r n).val = r₀.val + t n*l) ∧
      (∀ n, (F.pinned (r n)).Room (w + t n • v)) ∧
      (∀ n, dist (w + t n • v).2.1.2.2 w.2.1.2.2 ≤ β/256) := by
  obtain ⟨t,r,hn,ht,hr,ha⟩ := angular_ray (F:=F) (r₀:=r₀) hw v l
  have hx : Tendsto (fun n => w + t n • v) atTop (𝓝 w) := by
    simpa only [zero_smul,add_zero] using
      (tendsto_const_nhds (x:=w)).add (ht.smul (tendsto_const_nhds (x:=v)))
  obtain ⟨k,hk⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp hx) (β/256)
    (div_pos q.beta (by norm_num)))
  refine ⟨fun n => t (n+k),fun n => r (n+k),fun n => hn (n+k),
    ht.comp (tendsto_add_atTop_nat k),fun n => hr (n+k),fun n => ha (n+k),
    ?_⟩
  intro n
  have hh := (hk (n+k) (Nat.le_add_left k _)).le
  rw [Prod.dist_eq,max_le_iff] at hh
  have h₁ := hh.2
  rw [Prod.dist_eq,max_le_iff] at h₁
  have h₂ := h₁.1
  rw [Prod.dist_eq,max_le_iff] at h₂
  have h₃ := h₂.2
  rw [Prod.dist_eq,max_le_iff] at h₃
  exact h₃.2

theorem fixed_reference (g : (F.pinned r₁).Room u)
    (hg : dist u.2.1.2.2 w.2.1.2.2 ≤ β/256) :
    ∃ V : Shield.Reset.Reference (g.contact (reroute p r₁).bound (reroute p r₁).arc),
      V.G = (nativeRef p h).G := by
  exact ⟨anchoredRef p h g (anchor_near h g hg),rfl⟩

end ShapeGauges
end Critical.Shield.Method.Vary
end