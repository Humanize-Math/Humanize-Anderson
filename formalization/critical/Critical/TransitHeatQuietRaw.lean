import Critical.TransitHeatQuietPath
import Critical.AnnulusRawPrice
import Critical.AnnulusTransport

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatQuietRawInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def Motions (v : State) (D : ℝ) : Prop :=
  ∃ U : (ℕ → Ω) → UnitTorusOperator, p.Annular w U ∧ p.thermalMotion h U ∧
    p.Points h (direction v) U D

/-- A single raw perturbation works on a finite set of full steps.  The
restriction on levels states that no new noise coordinates are used in
the intervening window.  No terminal response is input. -/
def RawList (v : State) (f n : ℕ) (D : ℝ) : Prop :=
  ∃ (a : ℝ) (X : Tangent.Match.Velocity MatrixData), X.1 = 1 ∧
    v = reverseVelocity a w.2.1.2.1 X ∧
    0 ≤ D ∧ ∀ (pick : Fin (2*n+1) → ℕ) (hp : ∀ i, pick i+1 < j₀),
      (∀ i, A^f*s.grid.t (pick i+1) ≤ s.grid.t j₀ ∧
        s.grid.t j₀ ≤ A^(f+2+2*(4*n))*s.grid.t (pick i+1)) →
      ∃ (Γ I : Type) (_ : MeasurableSpace Γ) (d : h.RawMotion j₀ Γ I),
        (∀ i, d.off (pick i+1)) ∧ ∀ i, (s.full_trial ((hp i).trans_le p.bound)).blockNorm
          h a X (d.response (pick i)) ≤ ENNReal.ofReal D

def rawPrice (v : State) (c A D : ℝ) :=
  Real.exp (A/32)*(D+Real.exp (-2*A)) + driftCost (direction v) c A

theorem raw_tests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {y : ℝ}
      (p : s.Shot y) (h : s.Room w), -A ≤ y → A ≤ -w.1 →
      (∀ᶠ u in 𝓝 w, s.Room u) → ∀ {f n : ℕ} {c : ℝ}, p.QuietRead h f n c →
      ∀ {v : State} {D : ℝ}, ‖direction v‖ ≤ Real.exp (8*A) → p.RawList h v f n D →
      p.Motions h v (rawPrice v c A D) := by
  have ht : Tendsto (fun n : ℝ => Real.exp (-n)*φ.radius) atTop (𝓝 0) := by
    simpa only [zero_mul,Function.comp_def] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const φ.radius
  filter_upwards [RawMotion.transport W φ m B, RawMotion.fourth W φ m B,
    RawMotion.window_response W φ m B,eventually_ge_atTop (transportStart β),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with A hT hF hL hA hε
  intro s w y p h hy hw hu f n c hr v D hv hd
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
end Critical.Shield.Method.Vary
