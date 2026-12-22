import Critical.MeterRate

/-! A sufficient terminal condition at the physical strip parameters.
The random direction has a separated Gaussian representation, and
its only required smallness is the terminal two-point estimate. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory (Rules)
namespace Shot

variable {v : Input} {r : Rules} {C : ℝ} (p : s.Shot y)

def Annular (w : Input) (U : (ℕ → Ω) → UnitTorusOperator) : Prop :=
  ∃ (H Γ I : Type) (_ : NormedAddCommGroup H) (_ : NormedSpace ℝ H) (_ : CompleteSpace H)
    (_ : MeasurableSpace Γ) (ρ : Measure Γ) (_ : IsFiniteMeasure ρ)
    (b : Motion (ℕ → Ω) Γ I H) (L : (ℕ → Ω) → H →L[ℝ] UnitTorusOperator),
    U = (fun z => L z (b.average ρ z)) ∧ b.Usable ν₀ ρ (p.sample w) (p.gradient w L) ∧
    Integrable (fun z => (p.gradient w L z (b.average ρ z))^2) ν₀ ∧
    (∫ z, (p.gradient w L z (b.average ρ z))^2 ∂ν₀) ≤ Real.exp (crudePrice m*A)

def Terminal (w v : Input) (C : ℝ) : Prop :=
  ‖v‖ ≤ Real.exp (8*A) ∧ ∀ h : s.Room w,
    h.Exclusion (s.grid.firstFace y) (crudePrice m) ∧
    ∃ (U : (ℕ → Ω) → UnitTorusOperator) (σ D : ℝ), p.Annular w U ∧
      p.Oscillation h v U D ∧ σ ≤ -A/2 ∧ 0 ≤ D ∧ D ≤ C*Real.exp ((σ-y)/4)

theorem Terminal.checked {p : s.Shot y} (hs : p.Terminal w v C)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hu : β ≤ 1/100000000)
    (hc : 0 ≤ C) (hr : r.c ≤ 1/16)
    (hn : 32*C*(1+8/β)^2 ≤ N) (ha : N ≤ A)
    (hy : -2*β*N ≤ y) (ht : |q.setup.loss.K| ≤ A)
    (hp : ∀ h : s.Room w, (supply P).real (changed φ (Seed.copy W 0) (B/2) h.data.i) ≤
      Real.exp (-(crudePrice m+3)*A)) :
    p.Checked w v (cost r N) := by
  refine ⟨hs.1,fun h => ?_⟩
  obtain ⟨hf,U,σ,D,hb,ho,hσ,hd,hd'⟩ := hs.2 h
  obtain ⟨H,Γ,I,gi,si,ci,mi,ρ,ri,b,T,rfl,hz,hi,hq⟩ := hb
  have hh := p.signed_motion h hw (h.safe_price p.bound ht (hp h) hf) b hz hi hq hd ho
  have hj := read_cost q.beta hu hc hr hn ha hy hσ hd'
  exact ⟨hf,by linarith only [hh,hj]⟩

end Shot
end Gauge
end Critical.Shield.Method.Vary
