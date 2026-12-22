import Critical.OriginLocalPatch
import Critical.OriginLocalReach
import Critical.OriginReadReady

/-! A sequence of genuine parameter differences on the fixed mesh.
One tape per cutoff suffices, with a uniform enlargement of the
mollifier support. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orLocalDriveInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 170000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input}

structure Drive (s : Gauge W φ m B A) (w v : Input) where
  home : s.Room w
  step : ℕ → ℝ
  tends : Tendsto (fun n => (w,step n)) atTop (offsets w)
  along : ∀ n, s.Room (w+step n • v)
  size : ∀ n, (along n).data.i.ε ≤ 2*home.data.i.ε

theorem drive_exists (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input) :
    Nonempty (Drive s w v) := by
  let t (n : ℕ) := 1/((n:ℝ)+1)
  have ht : Tendsto (fun n => (w,t n)) atTop (offsets w) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => (by change 1/((n:ℝ)+1) ≠ 0; positivity)⟩
  have hh : Tendsto (fun n => w + t n • v) atTop (𝓝 w) := (offsets_move v).comp ht
  have hc : Continuous (fun u : Input => Real.exp (-(-u.1))) := by fun_prop
  obtain ⟨k,hk⟩ := eventually_atTop.mp ((hh.eventually hw).and
    (((hc.tendsto w).comp hh).eventually (ge_mem_nhds
      (show Real.exp (-(-w.1)) < 2*Real.exp (-(-w.1)) from
        lt_mul_of_one_lt_left (Real.exp_pos _) one_lt_two))))
  refine ⟨⟨hw.self_of_nhds,fun n => t (n+k),ht.comp (tendsto_add_atTop_nat k),
    fun n => (hk (n+k) (Nat.le_add_left _ _)).1,?_⟩⟩
  intro n
  rw [Room.data,Room.data,record_scale,record_scale]
  exact (hk (n+k) (Nat.le_add_left _ _)).2

namespace Drive
variable (d : Drive s w v)

def index : ℕ → Cutoff
  | 0 => d.home.data.i
  | n+1 => (d.along n).data.i

def trace (j : ℕ) := Paths.samples W φ m s.grid d.index j

theorem trace_meas (j : ℕ) : Measurable (d.trace j) :=
  Paths.samples_meas W φ m s.grid d.index j

theorem padding (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j)
    (hu : d.home.data.i.ε^2 ≤ RealAxis.HeatSymbol.time (-y)) (n : ℕ) :
    m.padding φ (d.index n) s.grid j ≤
      2*(max φ.radius 2 * Real.sqrt (RealAxis.HeatSymbol.time (-y))) := by
  have he := d.home.read_padding hj hy hu
  have hh : (d.index n).ε ≤ 2*d.home.data.i.ε := by
    cases n with
    | zero => rw [index,two_mul];exact le_add_of_nonneg_right d.home.data.i.positive.le
    | succ k => exact d.size k
  unfold Method.padding at he ⊢
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp he
  refine max_le ?_ ?_
  · rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hh φ.radius_nonneg).trans
      ((mul_assoc _ _ _).le.trans ((mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2)).trans_eq
       (mul_assoc _ _ _).symm))
  · exact h₂.trans (le_mul_of_one_le_left (mul_nonneg
      (φ.radius_nonneg.trans (le_max_left _ _)) (Real.sqrt_nonneg _)) one_le_two)

def shifted (j : ℕ) (u : ℕ → Tape j) (n : ℕ) :=
  (d.step n)⁻¹ • (((d.along n).play j j).V (u (n+1)) - (d.home.play j j).V (u 0))

def change (j : ℕ) (u : ℕ → Tape j) (n : ℕ) :=
  d.shifted j u n - (d.step n)⁻¹ •
    (((d.along n).play j 0).V (u (n+1)) - (d.home.play j 0).V (u 0))

theorem change_meas (j n : ℕ) :
    StronglyMeasurable (fun u => d.change j u n) :=
  by
    have h₀ (l : ℕ) : StronglyMeasurable
        (fun u : ℕ → Tape j => (d.home.play j l).V (u 0)) :=
      (d.home.play_measurable j l).comp_measurable (measurable_pi_apply 0)
    have h₁ (l : ℕ) : StronglyMeasurable
        (fun u : ℕ → Tape j => ((d.along n).play j l).V (u (n+1))) :=
      ((d.along n).play_measurable j l).comp_measurable (measurable_pi_apply (n+1))
    have h₂ (l : ℕ) : StronglyMeasurable (fun u : ℕ → Tape j => (d.step n)⁻¹ •
        (((d.along n).play j l).V (u (n+1)) - (d.home.play j l).V (u 0))) :=
      ((h₁ l).sub (h₀ l)).const_smul (d.step n)⁻¹
    exact (h₂ j).sub (h₂ 0)

end Drive
end Gauge
end Critical.Shield.Method.Vary
