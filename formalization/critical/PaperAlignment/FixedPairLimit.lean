import PaperAlignment.FixedGraphLimit
import PaperAlignment.FixedPairSlope

/-! A two-sided secant limit at perturbed base points. The matrix may
vary from pair to pair and is identical at the two ends of each secant. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {x₀ : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot y) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y

variable {X : ℝ} (b : g.Large X N) (hx₀ : Allows β w x₀)
  {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ} {θ : ℝ}

local notation "Pair" => Input × State
local notation "j₀" => g.grid.firstFace y
open Tangent
variable {x₁ : State}

variable (hmatrix : ∀ᶠ a : Pair in 𝓝 (w,x₀), Allows β a.1 a.2)
local notation "E₀" => h.safe j₀

theorem pair_move (v : Input) :
    Tendsto (fun a : Pair × ℝ => (a.1.1 + a.2 • v,a.1.2))
      (offsets (w,x₀)) (𝓝 (w,x₀)) := by
  have hc : Continuous (fun a : Pair × ℝ => (a.1.1+a.2 • v,a.1.2)) := by fun_prop
  simpa only [zero_smul,add_zero] using
    (hc.tendsto ((w,x₀),(0:ℝ))).mono_left
      (nhdsWithin_le_nhds (s := {a : Pair × ℝ | a.2 ≠ 0}))

theorem pair_offsets :
    Tendsto (fun a : Pair × ℝ => (a.1.1,a.2)) (offsets (w,x₀)) (offsets w) := by
  have hc : Continuous (fun a : Pair × ℝ => (a.1.1,a.2)) := by fun_prop
  exact tendsto_nhdsWithin_iff.mpr ⟨(hc.tendsto _).mono_left nhdsWithin_le_nhds,self_mem_nhdsWithin⟩

include hmatrix in
theorem pairSlope_limit (v : Input) (k : Grid 4) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (a : ℕ → Pair × ℝ) (ha : Tendsto a atTop (offsets (w,x₀))) :
    ∀ᵐ z ∂(ν₀).restrict (E₀), Tendsto (fun n => p.pairSlope v k (a n) z) atTop
      (𝓝 (p.testActual h hx₀ v k z)) := by
  let l (n : ℕ) := (a n).1
  let r (n : ℕ) : Pair := ((a n).1.1+(a n).2 • v,(a n).1.2)
  have hl : Tendsto l atTop (𝓝 (w,x₀)) := offsets_base.comp ha
  have hr : Tendsto r atTop (𝓝 (w,x₀)) := (pair_move v).comp ha
  have hm : ∀ᶠ t : Pair in 𝓝 (w,x₀), g.Room t.1 ∧ Allows β t.1 t.2 :=
    ((continuous_fst.tendsto (w,x₀)).eventually hw).and hmatrix
  have hf := hl.eventually hm
  have hg := hr.eventually hm
  have hL : Tendsto (fun n => (l n).1) atTop (𝓝 w) := (continuous_fst.tendsto _).comp hl
  have hR : Tendsto (fun n => (r n).1) atTop (𝓝 w) := (continuous_fst.tendsto _).comp hr
  have hM : Tendsto (fun n => (l n).2) atTop (𝓝 x₀) := (continuous_snd.tendsto _).comp hl
  have hd := path_differential v hw g.surface_coupled p.bound
    ((ae_restrict_mem (h.safe_meas p.bound)).mono fun _ hz => h.safe_good hz)
  have hd' := hd (fun n => ((a n).1.1,(a n).2)) (pair_offsets.comp ha)
  filter_upwards [hd',ae_restrict_of_ae (continuous_seq p.bound hw hL),
    ae_restrict_of_ae (continuous_seq p.bound hw hR)] with z hz ht ht'
  obtain ⟨h₁,h₂⟩ := p.graph_limit h hx₀ z k hl hf ht v.2.1
  have h₃ := (p.graph_limit h hx₀ z k hr hg ht' v.2.1).1
  have he : Continuous (fun t : UnitTorusOperator × UnitTorusL2 => t.1 t.2) :=
    continuous_fst.clm_apply continuous_snd
  have hu := (he.tendsto _).comp (hz.prodMk_nhds h₁)
  have hi := Complex.continuous_re.continuousAt.tendsto.comp
    ((h₂.add hu).inner (𝕜 := ℂ) h₃)
  have hh := (((ref_continuity (y:=y) k hx₀.1).tendsto.comp hM).pow 2).neg.mul hi
  refine hh.congr' ?_
  filter_upwards [hf,hg,ha.eventually self_mem_nhdsWithin] with n h₁ h₂ h₃
  have hn : (a n).2 ≠ 0 := h₃
  dsimp only [Function.comp_def,l,r] at h₁ h₂ ⊢
  rw [pairSlope,if_pos (And.intro h₁.1 (And.intro h₁.2 h₂)),
    p.fixed_pair_value h₁.1 h₁.2 k z h₂.1 h₂.2 hn]
  rw [show p.graphVector z k (a n).1 = _ from p.graphVector_eq h₁.1 h₁.2 z k,
    p.graphVector_eq h₂.1 h₂.2]
  rfl


end Shot
end Gauge
end Critical.Shield.Method.Vary
