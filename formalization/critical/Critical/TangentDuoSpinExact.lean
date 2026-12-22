import Critical.TangentDuoTwinLaw
import Critical.TangentDuoSpinStable
import Critical.TangentDuoPanelCorner

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinExactFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}



variable {h : s.Room w} {D₀ : ℝ}


open Cubic.Warm Even
open Alarm.OffBall Alarm.Selection

namespace Board
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0

open Cubic.Feed (duoScale)
open Tangent.Match
open FlatBoard Room
local notation "PT" => UnitTorus × UnitTorus


open FreeSum

private theorem spin_twin_price (m : Method q.setup) (K : ℝ) (hA : 1 ≤ A) :
    Real.exp (-256*(2*(frozenExponent q m.H K*A))) +
      Real.exp (-(restartPrice m K + 2)*A) ≤ Real.exp (-256*((historyExponent m+63)*A)) := by
  let c := frozenExponent q m.H K
  let v := Real.exp (-256*((historyExponent m+64)*A))
  have hk : historyExponent m + 64 ≤ 2*c := by
    unfold c
    linarith only [frozenExponent_history m K,historyExponent_nonneg m]
  have h₁ : Real.exp (-256*(2*(c*A))) ≤ v :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hk (zero_le_one.trans hA)])
  have h₂ : Real.exp (-(restartPrice m K + 2)*A) ≤ v := by
    apply Real.exp_le_exp.mpr
    have hu : 256*(historyExponent m+64) ≤ restartPrice m K+2 := by
      unfold restartPrice
      linarith only [frozenExponent_history m K,historyExponent_nonneg m]
    linarith only [mul_le_mul_of_nonneg_right hu (zero_le_one.trans hA)]
  refine (add_le_add h₁ h₂).trans ?_
  rw [← two_mul]
  have he : 2 ≤ Real.exp (256*A) :=
    le_trans (by linarith only [hA]) (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  exact le_of_eq (by ring)

variable [StandardBorelSpace Ω]

theorem spin_independent
    (hcover : RestartCover W φ m B K)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hpat : Room.TerminalKernel W φ m B K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
    ∀ᶠ D₀ in atTop, ∀ᶠ N in atTop, ∀ {A M : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M)
      (p : FlatBoard d.room.self_of_nhds θ D₀),
      (-A,x,0) ∈ Plate β J A → Through (s.sample x) P (-β*A) (2*R) →
      ∀ i, ∀ hi : i < p.grid.part.count, p.SpinIndependent hi x.2.1 := by
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  unfold Room.TerminalKernel at hpat
  dsimp only at hpat
  filter_upwards [ht.eventually hpat,
    ht.eventually (terminal_safe (restartPrice_nonneg m K) family hh hB hδ hβ hT hcover.1 hcover.2)]
    with R hp hs
  filter_upwards [ht.eventually hp,ht.eventually hs] with J hp hs
  intro θ hθ hθ'
  filter_upwards [hp hθ hθ'] with D₀ hp
  obtain ⟨T,hT'⟩ := eventually_atTop.1 (hp.and (hs.and
    (gradient_budget q.setup φ (show (0:ℝ)<1 by norm_num) hθ 1 D₀)))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (1/β),
     Real.tendsto_log_atTop.eventually (eventually_ge_atTop (200:ℝ))]
    with N hn hn' hd' A M x s d p hP hrun i hi hl hu
  obtain ⟨ho,hs,hA,hlog,hφ,_⟩ := hT' A (hn.trans d.fit.low)
  have hA' : 1 ≤ A := by linarith only [hA]
  have hβ' : 1 ≤ β*A := (div_le_iff₀' q.beta).mp (hn'.trans d.fit.low)
  letI := p.turn_pos hi
  let h := d.room.self_of_nhds
  let y := s.flat_shot p.grid i
  let r := p.grid.scale i
  let n := p.grid.cells ⟨i,hi⟩
  let k := s.grid.firstFace (p.grid.atTime i)
  have hx : Trajectory.Body.Safe β (2*J) A x := by
    have h₁ : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at h₁
  have hk : k < s.grid.k := p.panel_bound hβ i
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos _
  have he : 1/(n:ℝ) ≤ r := (div_le_iff₀' hn).mpr (p.turn_spacing hi).1
  have hc' : r ≤ 2*(1/(n:ℝ)) := by
    rw [←mul_div_assoc,mul_one]
    exact (le_div_iff₀' hn).mpr (p.turn_spacing hi).2
  have h₀ : -A ≤ p.grid.atTime i := by
    refine le_trans ?_ (p.grid.ordered (Nat.zero_le _))
    rw [p.grid.first,Radii.firstTime,← Real.exp_le_exp,
      Real.exp_log (p.grid.fit.pos (Nat.zero_le _))]
    refine le_trans ?_ (p.grid.fit.brackets (Nat.zero_le _)).1
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),p.grid.fit.time_zero]
    have hlog' := hd'.trans (Real.log_le_log (zero_lt_one.trans d.fit.positive) d.fit.low)
    refine le_trans (mul_le_mul_of_nonneg_left
      (show 2 ≤ Real.exp (Real.log A / 100) from le_trans
        (by linarith only [hlog']) (Real.add_one_le_exp _)) (Real.exp_pos _).le) ?_
    rw [←Real.exp_add,Real.exp_le_exp]
  have hlt : k ≤ s.grid.firstFace (-β*A) := by
    have hb := p.terminal_levels hi.le
    change k ≤ s.grid.firstFace (p.grid.atTime p.grid.part.count) at hb
    rwa [p.grid.last] at hb
  obtain ⟨E,hE,hμ,hz⟩ := ho h hk y.arc h₀ (p.terminal_before hi) rfl hx hrun
    (p.spin_radii (by simp) hβ' hφ i).2.2 he hc'
  intro v t
  refine ⟨E ∪ (h.safe k)ᶜ,hE.union (h.safe_meas hk.le).compl,
    (measureReal_union_le _ _).trans ((add_le_add hμ (hs h hx hrun k hlt)).trans
      (spin_twin_price m K hA')),?_⟩
  intro j
  filter_upwards [hz t j] with z h₁ h₂ h₃ u a p' hp'
  exact (Complex.abs_re_le_norm _).trans
    (h₁ (fun e => h₂ (.inl e)) (fun e => h₃ (.inl e))
      (Classical.byContradiction fun e => h₂ (.inr e))
      (Classical.byContradiction fun e => h₃ (.inr e)) a p' hp')

end Board
end Gauge
end Critical.Shield.Method.Vary
