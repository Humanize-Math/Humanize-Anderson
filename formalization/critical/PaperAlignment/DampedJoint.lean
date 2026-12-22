import PaperAlignment.DampedBoard
import PaperAlignment.FixedJoint
import PaperAlignment.DecayPrepare


/-! Isolate a single rule controlling all three classes of readings.
This uses the local flight construction before taking any mass line. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary


variable [StandardBorelSpace Ω] [Nonempty Ω]

def DampedJoint {β : ℝ} {q : Seed.Plan β} (m : Method q.setup) (B α : ℝ) : Prop :=
  ∃ᶠ R in atTop, ∃ᶠ J in atTop,
    ∃ (a : Rules) (C θ M : ℝ), 0 < M ∧ 0 < θ ∧ θ ≤ 1/5000 ∧ a.δ ≤ 1/400 ∧
      LensWindow W φ m B J R α a ∧
      (∀ E : ℝ, ∀ᶠ N in atTop,
        ∀ {n : ℕ} {A M θ : ℝ} {w : ℝ × Body × Body} {s : Gauge W φ m B A} (d : Gauge.Board s w N θ M),
          ActiveCenter W φ m B J R N n w → ⌊A⌋₊ = n → A = max N (n:ℝ) →
          let T := s.measurements d.fit d.small d.room (d.price d.cumulant d.fourth)
          ∀ v, Shooting.Decays N A θ C w.2.1.2.1 (Gauge.leading w.2.1) T v → d.ScalarTests v E) ∧
      ∀ᶠ N in atTop, a.Local N ∧ DecayOnStrip W φ m B J R N C θ M a ∧ ObservesMean W φ m B J R N a ∧
        DiagonalTests W φ m B J R N a ∧ Gauge.FixedTests W φ m B J R N a ∧
        Gauge.PatchTests W φ m B J R N a ∧
        GoodSpeeds W φ m B J R N C θ a ∧
        (∀ n, activeStrip N n → ∀ η > 0, Nonempty (Rules.PaperField a N n η))

variable {φ W u d s m} {r : Contact.Rates}
variable {G : ℝ → ℝ → DirectionTest}

theorem DecayTested.damped (hu : d.s.β ≤ 1/100000000)
    (h : DecayTested φ W d s m (fun J R => Gauge.guardReference W φ m B J R (G J R)) B) (hb : 0 < B) (g : Alarm.Family m)
    (hpeel : ∀ J : ℝ, ∃ e : Method.TailRange, Method.PeelControl W φ s m 2 B J r e)
    (hsc : ∀ J : ℝ, Spatial.ScarceAt W φ m 2 B J (r.height φ d.s.β J))
    (hG : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hclip : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m+2) (B/2))
    (hcov : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Covered W φ m B J R N)
    (hcore : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Core W φ m B J R N)
    (hv : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ a : Rules, ∀ᶠ N in atTop,
      Gain W φ m B J R (r.height φ d.s.β J) N a)
    (hreset : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {C : ℝ} (a₀ : Rules),
       LensWindow W φ m B J R α (observe W φ m B J R
         (observe W φ m.half B J R (observeEnd W φ m B J R C α a₀)))) :
    DampedJoint φ W m B α := by
  have hdouble : Tendsto (fun R : ℝ => 2*R) atTop atTop :=
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_mul_atTop (by norm_num)
  refine ((h.and_eventually hcov).and_eventually (hv.and (hreset.and (hcore.and
    ((hdouble.eventually hv).and (eventually_ge_atTop (40:ℝ))))))).mono ?_

  rintro R ⟨⟨hR,hcov⟩,hv,hf',ht',hv',hlarge⟩
  refine ((hR.and_eventually hcov).and_eventually (hv.and (hf'.and (ht'.and (hv'.and
    (large_height φ r s.beta (3*R))))))).mono ?_
  rintro J ⟨⟨hJ,hcov⟩,hg,hf,ht',hg',hU⟩
  obtain ⟨e,he⟩ := hpeel J
  obtain ⟨X,hX⟩ := Gauge.physical_diagonal he hb hu g hclip
  obtain ⟨Y,hY⟩ := Gauge.physical_fixed he hb hu g hclip
  obtain ⟨U,hU'⟩ := Gauge.physical_patch he hb hu g hclip
  obtain ⟨C,K,δ,c,hk,hd,hc,hC,hK,hk',hd',hd₀,hr,hr',θ,hθ,hθ',M,hM,hb'⟩ :=
    hJ (max 0 (max U (max X Y))) (d.s.β/960) (div_pos s.beta (by norm_num))
  let D₀ := FieldSpeed.guard W φ m B J R C θ (Gauge.guardReference W φ m B J R (G J R))
  let a₀ := D₀.limitRule (Gauge.physicalRule W φ m B J R hk hd hc)
  let a := Gauge.wideInstrument W φ m B J R hk hd hc C α
  let v := D₀.limitRule (observe W φ m B J R a)
  have heq : v = observe W φ m B J R
      (observe W φ m.half B J R (observeEnd W φ m B J R C α (observeBoth W φ m B J R a₀))) := by
    unfold v a Gauge.wideInstrument a₀ observeBoth
    rw [limit_observe,limit_observe,limit_observeEnd,limit_observeWide,limit_observeWide]
  have hlens : LensWindow W φ m B J R α v := by
    rw [heq]
    exact hf _
  have hmean : ∀ᶠ N in atTop, ObservesMean W φ m B J R N v := by
    rw [heq]
    exact observe_means _ _ _ _ _ _ _
  have hc₀ : 0 ≤ C := (le_max_left _ _).trans hC
  refine ⟨v,C,θ,M,hM,hθ,hθ',hd',hlens,?_,?_⟩
  · intro E
    filter_upwards [Gauge.Board.scalar_tests W φ m J R C E hu hc₀ hclip,hcov] with N hn hh
    exact hn hh
  have hk' := (le_max_right _ _).trans hk'
  have hh : v.c ≤ d.s.β/960 := hr'
  have hu₀ : U ≤ v.K := (le_max_left _ _).trans hk'
  have hk' := (le_max_right _ _).trans hk'
  have hx : X ≤ v.K := (le_max_left X Y).trans hk'
  have hy : Y ≤ v.K := (le_max_right X Y).trans hk'
  have hc' : 4*v.c ≤ d.s.β/240 := by linarith only [hh]
  have hval := Gauge.boundary_values hb hu g hlarge
    (by linarith only [hU]) hG (hsc J) (hg' v)
  filter_upwards [hU' (r:=v) hu₀ R,hY (r:=v) hy (by linarith only [hh,hu]) R,
    hX (r:=v) hx (by linarith only [hh,hu]) R,hg v,hval,ht',
    tested_physical (W:=W) (φ:=φ) (m:=m) (B:=B) (J:=J) (R:=R) D₀ hk hd hc C α,
    hb',hmean,eventually_gt_atTop (0:ℝ)] with N href hfixed hn hg₁ h₁ ht₁ htest hloc hmean hN
  have hval' : Gauge.BoundaryValues W φ m B J R N (Real.exp (-(4*v.c*N))) := by
    intro A M L g' v' x hA hM hL hu hx hp
    obtain ⟨hvar,hmat⟩ := h₁ g' v' hA hM hL hu hx hp
    have hfee := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc' hN.le))
    exact ⟨hvar.trans hfee,fun i l => (hmat i l).trans hfee⟩
  refine ⟨hloc.1,hloc.2,hmean,hn hg₁ hval' ht₁ htest,
    hfixed hg₁ hval' ht₁ htest,href hg₁ hval' ht₁ ?_,?_,fun _ ha _ he => hloc.1.paper ha hN he⟩
  · intro n w x hx
    exact ((D₀.good (observe W φ m B J R a)).mp hx).2.1.2
  intro n hstrip w L hsite x hx
  exact ((D₀.good (observe W φ m B J R a)).mp hx).2.2 hstrip L hsite

end Critical.Trajectory.Chart
