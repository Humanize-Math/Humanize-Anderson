import Critical.AnnulusFreeCrudeSparse
import Critical.AnnulusFreeCrudeChain

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance crudeLengthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Spatial.Quartic

open Board Channel



open Spatial.Gate

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem grid_window (s : Gauge W φ m B A)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ Real.exp A)
    {γ : ℝ} {L : ℕ} (hγ : 1 < (L:ℝ)*γ) :
    1 < (Real.exp (2*γ*A)^2)^L * s.startTime := by
  have hh : 0 < 8*(2+1+B+1) := by have := (s.start 0).hb; positivity
  have hA := s.pos
  have he : Real.exp (-A)^2 ≤ Real.exp 2 * (8*(2+1+B+1)) * s.startTime := by
    rw [Gauge.startTime,Seed.micro,record_length,← mul_div_assoc, mul_right_comm (Real.exp 2),
      mul_div_cancel_right₀ _ hh.ne',← Real.exp_add, sq,← Real.exp_add,Real.exp_le_exp]
    linarith only [Nat.floor_le hA.le]
  have hx : 1 ≤ Real.exp (3*A)*s.startTime := by
    calc
      _ = Real.exp (2*A) * Real.exp (-A)^2 := by
        rw [sq,← Real.exp_add,← Real.exp_add,show 2*A+(-A + -A) = 0 by ring,Real.exp_zero]
      _ ≤ Real.exp (2*A) * (Real.exp A*s.startTime) :=
        mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_right hB s.startTime_pos.le))
          (Real.exp_pos _).le
      _ = _ := by rw [←mul_assoc,← Real.exp_add,show 2*A+A = 3*A by ring]
  refine hx.trans_lt (mul_lt_mul_of_pos_right ?_ s.startTime_pos)
  rw [←pow_mul,←Real.exp_nat_mul,Real.exp_lt_exp]
  push_cast
  linarith only [hA,mul_lt_mul_of_pos_right hγ hA]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem short_chains {k J L : ℕ} (hk : k ≤ s.grid.k)
    {γ : ℝ} (hg : 0 < γ) (ht : 1 < (Real.exp (2*γ*A)^2)^L * s.startTime)
    {F : ℕ → C(UnitTorus,ℝ)} (hz : Spatial.Gate.Sparse F (diameterAt s) k J (rangeFactor s)
      (Real.exp (2*γ*A)^2)) :
    ∀ q₀ : ℝ, ∀ j < k, Spatial.Gate.zone F (diameterAt s) (rangeFactor s) q₀ ((J+1)*L) j = Set.univ := by
  have hq : 1 ≤ Real.exp (2*γ*A)^2 := one_le_pow₀ (Real.one_le_exp_iff.mpr
    (by have := s.pos; positivity))
  have hd : 0 ≤ rangeFactor s := by have hm := m.size; unfold rangeFactor; positivity
  intro q₀ j hj
  exact hz.zone_full hq hd (fun i _ => (s.grid.pos (i+1)).le)
    (fun i j hi hj => s.grid.increasing (Nat.succ_le_succ hi.le) (hj.trans_le hk))
    (fun i hi => s.grid.first (i+1) (hi.trans_le hk)) hj
    ((s.grid.unit (j+1) (hj.trans_le hk)).trans_lt ht)

/-- A fixed bound for chains, independent of both the observation scale
and the time ratio chosen in the definition of the zone. -/
theorem jump_chain {u : ℝ} (g : SensorSetup W φ m B K u)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ,
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) {t : ℝ} (_y : s.Shot t),
      t ≤ -β*A → (-A,x,0) ∈ Plate β J A →
      Through (s.sample x) P (-β*A) (2*R) →
      let k := s.grid.firstFace t
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*(2*(frozenExponent q m.H K*A))) ∧
        ∀ z ∉ E, ∀ q₀ : ℝ, ∀ j < k,
          Spatial.Gate.zone (fun i => h.frozenMask i z) (diameterAt s) (rangeFactor s) q₀ n j = Set.univ := by
  filter_upwards [jump_sparse g hB family hT hh hδ hβ] with R hr
  filter_upwards [hr] with J hj
  obtain ⟨γ,hγ,n,hs⟩ := hj
  obtain ⟨L,hL⟩ := exists_nat_gt (1/γ)
  have hl := (div_lt_iff₀ hγ).mp hL
  refine ⟨(n+1)*L,?_⟩
  filter_upwards [hs, Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (Real.exp 2 * (8*(2+1+B+1))))] with A he hA
  intro s x h t y hy hP hrun k
  obtain ⟨E,hE,hμ,hz⟩ := he h y hy hP hrun
  exact ⟨E,hE,hμ,fun z hnot => short_chains y.bound hγ (grid_window s hA hl) (hz z hnot)⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
