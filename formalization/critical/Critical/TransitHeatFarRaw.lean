import Critical.TransitHeatFarPath
import Critical.TransitHeatQuietMotion
import Critical.AnnulusRawPrice
import Critical.AnnulusTransport

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatFarRawInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


open Backheat Room
open scoped ENNReal
open Tangent Tangent.Match Trajectory
open Lifts (MatrixData)

variable [StandardBorelSpace Ω] [Nonempty Ω]

def StripMotions (v : State) (D : ℝ) : Prop :=
  ∃ U : (ℕ → Ω) → UnitTorusOperator, p.Annular w U ∧ p.thermalMotion h U ∧
    Local (a₀) ν (p.terminal h (direction v) (p.shiftedJet h (direction v) U)) D

theorem strip_tests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {y : ℝ}
      (p : s.Shot y) (h : s.Room w), -A ≤ y → A ≤ -w.1 →
      (∀ᶠ u in 𝓝 w, s.Room u) → ∀ {f n : ℕ}, p.StripRead h f n →
      ∀ {v : State} {D : ℝ}, ‖direction v‖ ≤ Real.exp (8*A) → p.RawList h v f n D →
      p.StripMotions h v (Rate (direction v) A D y) := by
  have ht : Tendsto (fun n : ℝ => Real.exp (-n)*φ.radius) atTop (𝓝 0) := by
    simpa only [zero_mul,Function.comp_def] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const φ.radius
  filter_upwards [RawMotion.transport W φ m B, RawMotion.fourth W φ m B,
    RawMotion.window_response W φ m B,eventually_ge_atTop (transportStart β),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with A hT hF hL hA hε
  intro s w y p h hy hw hu f n hr v D hv hd
  have hi : h.data.i.ε * φ.radius < 1/2 := by
    rw [Room.data,record_scale]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg hw)) φ.radius_nonneg) hε
  obtain ⟨pick,hp,ht,he⟩ := hr
  obtain ⟨a,X,hX,rfl,hD,ha⟩ := hd
  obtain ⟨Γ,I,_,d,h₀,h₁⟩ := ha pick hp ht
  obtain ⟨h₂,h₃⟩ := hT h p hi d
  refine ⟨_,h₃.annular hA hy,h₂.thermal hA hy,?_⟩
  have h₄ := hF h hi d _ p.bound
  exact he a X hX hv (hL h hu hi d)
    (fun i l hl u hu => (h₀ i u hu).trans_le (Nat.succ_le_succ (Finset.mem_Ico.mp hl).1))
    (d.strong p.bound) h₄.1 h₄.2 hD h₁

end Gauge.Shot

namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Alarm.OffBall Shot.Backheat
open Trajectory (direction)
variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- Every input used for this transport is an earlier full-step read, a
finite-measurement raw grid perturbation or a single-cell probability
beyond the physical cutoff. -/
def StripInputs (h : s.Room w) (y : ℝ) (f n : ℕ) : Prop :=
  ∀ p : s.Shot y, ∀ {v : State} {D : ℝ}, ‖direction v‖ ≤ Real.exp (8*A) →
    p.RawList h v f n D → p.StripMotions h v (Rate (direction v) A D y)

theorem late_strips (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (hc : Clipping W φ (scatterPrice m+10) B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    {b : ℝ} (hb : 0 < b) (hw : heatWidth W φ m B hb K ≤ m.C)
    (hl : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧ ∀ f : ℕ, 2 ≤ f → ∀ᶠ A in atTop,
    ∀ (s : Gauge W φ m B A) {w : Input} {y : ℝ} (_p : s.Shot y)
      (h : s.Room w),
      w ∈ Plate β J A → -A/100 ≤ y → y ≤ -β*A/2 → s.BeforeShot w y (2*R) →
      (∀ᶠ u in 𝓝 w, s.Room u) →
      h.LateCells (s.grid.firstFace y) (Real.exp ((12/5)*y)) → StripInputs h y f n := by
  have H := late_pairs W φ m hB d hc hT hh hδ hu hb hw hl hg
  have ht := (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually H
  filter_upwards [ht] with R h₁
  filter_upwards [h₁] with J h₁
  obtain ⟨n,hn,h₁⟩ := h₁
  refine ⟨n,hn,?_⟩
  intro f hf
  filter_upwards [h₁ f hf,strip_tests W φ m B] with A he hr
  intro s w y p h hP hx hy hs hW hlate p' v D hv hd
  exact hr p' h (by linarith only [s.pos,hx]) hP.1 hW (he s p h hP hx hy hs hW hlate) hv hd


end Gauge
end Critical.Shield.Method.Vary
