import Critical.SpatialIncrement
import Critical.SpatialConvert
import Critical.SpatialMask
import Critical.ResetAvailable
import Critical.AlarmMorreyPast
import Critical.AlarmMaskTransfer

/-! Any additions with heat time at most the test time can be kept
inside the inverse. The argument includes the last post-insertion
sample, whether or not its outgoing time interval is empty. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}

theorem prepare {q : Plan β} (p : Paint Z) (r : Mesh q.setup N τ) (hn : 0 < n)
    (d : Sample Z) (z : Z) (hk : j ≤ r.k)
    (hcost : q.setup.loss.K*N*(64*q.setup.M/n^2) ≤ 1) (hw : 0 < w)
    (hl : r.t j/n^2 ≤ w^2) (h₀ : Prepared (d.V z) w 0) :
    Prepared (((p.flow r hn).before d j).V z) w Method.heatCost := by
  let f := p.flow r hn
  have hc := q.setup.nonneg
  have hi (l : ℕ) (hl' : l ≤ j) :
      Prepared ((f.before d l).V z) w ((l:ℝ)*fee q.setup.M n) := by
    induction l with
    | zero =>
      rw [Flow.before,Nat.cast_zero,zero_mul]
      exact h₀
    | succ l ih =>
      have ht : r.t (l+1)/n^2 ≤ w^2 :=
        (div_le_div_of_nonneg_right (r.increasing hl' hk) (sq_nonneg _)).trans hl
      have hh : Prepared ((f.layer d l).U (fun _ => true) z) w (fee q.setup.M n) := by
        intro ψ k g h₁
        have hsmall : r.t (l+1)/n^2*(4*k)^2 ≤ 1 := by
          refine (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans ?_
          rw [mul_comm,← mul_pow]
          have := g.nonneg
          exact pow_le_one₀ (by positivity) h₁
        exact insertion g hc (r.pos (l+1)) (div_pos (r.pos _) (sq_pos_of_pos hn))
          rfl hsmall (χ_measurable _) (χ_range _)
          (cells ((p.masks r).cell l) (fun _ => true) z)
      rw [Nat.cast_succ,add_mul,one_mul]
      intro ψ k g h₁
      exact Prepared.add (ih (Nat.le_of_succ_le hl')) hh g h₁
  have hg := (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hk).trans r.count)
    (show 0 ≤ 64*q.setup.M/n^2 by positivity)).trans hcost
  have hv : 0 ≤ Method.heatCost := by unfold Method.heatCost; positivity
  have hfee : (j:ℝ)*fee q.setup.M n ≤ Method.heatCost :=
    le_trans (le_of_eq (by unfold fee Method.heatCost; ring))
      (mul_le_of_le_one_right hv hg)
  intro ψ k g h₁
  exact Prepared.mono (hi j le_rfl) hfee g h₁

theorem prepared (h : a.Origin W₀ φ L B) (z : Space Ω) (hj : j ≤ a.r.k)
    (hw : 0 < w) (hl : a.r.t j/(⌊a.i.length⌋₊:ℝ)^2 ≤ w^2) :
    Prepared ((a.pre j).V z) w Method.heatCost := by
  obtain ⟨N,i,c,x,G,hG,hn,r,fit,_,_,_,_,rfl⟩ := h
  let d := sample φ (Seed.copy W₀ 0) B i c (matrixKinetic G hG)
  let a := matrixHeat G hG
  let p := (m.rule W₀ r a ⌊i.length⌋₊).paint r hn d
  intro ψ k g h₁
  exact prepare (q := q) p r hn d z hj fit.loss hw hl
    (initial φ (Seed.copy W₀ 0) B i c _ z w) g h₁

end Critical.Shield.Spatial
