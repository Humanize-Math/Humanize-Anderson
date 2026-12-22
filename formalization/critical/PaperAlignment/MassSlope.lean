import PaperAlignment.UniformTracks



noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance massSlopeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

open Tangent
open Trajectory (RightSlope)
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {Q X σ : ℝ} {e : State}
local notation "line₀" => secantPath p z c k i
local notation "pt₀" => secantInput L (secantPath p z c k i) r

open Tangent.Radii Tangent.Cylindrical.Local.Lattice
variable {θ S U V M : ℝ} {f : ℝ → State} {h : v.Room (-L,f r,0)}
variable {hb : β ≤ 1/100000000}

variable {K₀ C₀ : ℝ}

variable {ρ₀ : ℝ}


open scoped Interval
variable {n : ℕ} {E : ℝ}

theorem NaturalBound.mass_deriv (h : v.NaturalBound p z c 1 0 n r E θ M S) :
    massWeight L * |deriv c r| ≤ 4*E*(‖kinetic z-kinetic p‖ + |clock z-clock p|/(n:ℝ)) := by
  obtain ⟨e,he,d,p₀,_,_,_,_,hu⟩ := h
  let a := Tangent.Radii.radius L L θ 0
  let Y := fixedColumn a (secantPath p z c 1 0 r).2.1 e
  have hd : 0 ≤ (p₀.terminalRows.series Y).largest p₀.grid.part.count :=
    (show 0 ≤ p₀.terminalRows.D 0 Y from ENNReal.toReal_nonneg).trans
      ((p₀.terminalRows.series Y).le_largest (Nat.zero_le _))
  have h₀ : HasDerivAt c e.1 r := by
    have hh := he.fst
    change HasDerivAt (fun t => c (GridLine.segmentAt 1 0 t)) e.1 r at hh
    simpa [GridLine.segmentAt,GridLine.part] using hh
  have hm : a^2*|e.1| ≤ E*secantNorm n p z 1 := (le_add_of_nonneg_right hd).trans hu
  rw [h₀.deriv]
  refine (mul_le_mul_of_nonneg_right (massWeight_start p₀.grid.fit) (abs_nonneg _)).trans ?_
  rw [mul_assoc, mul_assoc 4 E]
  simpa [secantNorm,GridLine.part,a] using mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 4)

theorem TargetTrack.mass_lip (h : v.TargetTrack J R T ρ₀ p z c)
    (hd : ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 → v.NaturalBound p z c 1 0 n r E θ M S) :
    massWeight L * |c 1 - c 0| ≤ 4*E*(‖kinetic z-kinetic p‖ + |clock z-clock p|/(n:ℝ)) := by
  let U := 4*E*(‖kinetic z-kinetic p‖ + |clock z-clock p|/(n:ℝ))
  obtain ⟨H,hH⟩ := h.1
  have hp := massWeight_pos v.pos
  have hc : Secant.Piece c 0 (U/massWeight L) := by
    refine ⟨hH.continuous,⟨H,hH.lipschitzOnWith⟩,deriv c,
      hH.ae_differentiableAt_real.mono (fun _ hh => hh.hasDerivAt),?_⟩
    have hne : ∀ᵐ t : ℝ, t ≠ 1 := ae_iff.mpr (by simp)
    filter_upwards [hd,hne] with t ht hu hi
    rw [Set.uIoc_of_le zero_le_one] at hi
    rw [sub_zero,Real.norm_eq_abs,le_div_iff₀' hp]
    exact (ht ⟨hi.1,lt_of_le_of_ne hi.2 hu⟩).mass_deriv
  have hw := hc.bound
  rwa [sub_zero,Real.norm_eq_abs,le_div_iff₀' hp] at hw

end Gauge
end Critical.Shield.Method.Vary
