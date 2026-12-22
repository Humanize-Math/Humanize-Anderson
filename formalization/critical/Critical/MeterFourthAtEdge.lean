import Critical.MeterLeftFourth
import Critical.MeterVarianceCharge

/-! At an integer use the two actual first faces, which may have
different indices. The incoming field is obtained by a left limit. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance opticalOnBoundaryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 93000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge
open Alarm.Mass.Force
open Reset (LeftApproach IncomingFacts)
variable {C : ℝ} {g : Gauge W φ m B A}

theorem first_observation (g : Gauge W φ m B A)
    (hb : 0 < B) (hβ : β ≤ 1/100000000) (ha : N ≤ A) (hl : A ≤ 2*N) :
    g.grid.firstFace (-N/100) ≤ g.grid.k ∧
      -N/100 ∈ g.grid.arc (g.grid.firstFace (-N/100)) := by
  have h₀ : g.grid.logPoint 0 ≤ -A := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _),g.grid.start]
    have hτ := micro_sq_le (L:=2+1) (by norm_num) hb (record g.pos 0).i
    have ht := micro_pos (g.start 0).hl (g.start 0).hb (record g.pos 0).i
    have he := Real.log_le_log (Real.sqrt_pos.mpr ht) (Real.sqrt_le_sqrt hτ)
    rwa [record_scale,Real.sqrt_sq (Real.exp_pos _).le,Real.log_exp] at he
  have he : g.grid.logPoint g.grid.k = -β*A := by
    rw [Mesh.logPoint,min_self,g.grid.stop,Real.sqrt_eq_rpow,← Real.exp_mul,Real.log_exp]
    ring
  exact g.grid.first_spec (h₀.trans (by linarith only [ha,g.pos])) (by
    rw [he]
    linarith only [hl,g.pos,mul_le_mul_of_nonneg_right hβ g.pos.le])

theorem fourth_incoming (d : LeftApproach W φ m B J R A M g x (-β*L))
    (h : FourthAt W φ m B J (2*R) N C)
    (hs : ∀ l ≥ N, Nonempty (Gauge W φ m B l))
    (hb : 0 < B) (hβ : β ≤ 1/100000000)
    (ha : N ≤ A) (hl : M ≤ L) (hu : L ≤ 2*N) :
    FourthBound (supply P) (Alarm.Kernel.constant (g.scanField M x (-N/100))) C := by
  have ha' := d.lower M d.last
  obtain ⟨hi,hi'⟩ := first_observation g hb hβ ha (ha'.trans (hl.trans hu))
  refine d.fourth (i:=g.grid.firstFace (-N/100)) (u:=-N/100) (C:=C) hi hi' ?_
  intro n
  have h₁ := d.lower _ (d.inside n)
  have h₂ := (d.before n).trans_le hl
  obtain ⟨w⟩ := hs _ (ha.trans h₁)
  have ht := (g.through (R:=2*R) (y:=-β*L) w (d.f (d.r n)) h₁ (d.strip n)
    (mul_lt_mul_of_neg_left h₂ (neg_neg_of_pos q.beta))).mp (d.cap n)
  exact h g w ha h₁ (d.strip n) h₂.le hu (d.safe _ (d.inside n)) ht

end Gauge
end Critical.Shield.Method.Vary
