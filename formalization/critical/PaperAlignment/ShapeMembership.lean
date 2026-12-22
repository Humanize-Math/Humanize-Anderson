import PaperAlignment.ShapeArrayBase
import PaperAlignment.VaryCrossComplete

/-! Any nonzero weak limit along a moving matrix sequence is a member
of the original, centered family at exactly the same raw coupling. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u m : ℝ} {x : ℕ → Frame} {c : ℕ → ℝ}


open Shield.Method.Vary

theorem standard_membership {Ξ : Type} [MeasurableSpace Ξ] [StandardBorelSpace Ξ]
    [Nonempty Ξ] {Q : ProbabilityMeasure Ξ}
    (φ : UnitTorusMollifier)
    (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ξ)) (u : ℝ) :
    Inclusion φ V u := by
  intro x c ν hw hν hpos
  obtain ⟨α,d,s,m,B,hα,b,J,A,r,k,p,f,z,hb,hr⟩ :=
    Trajectory.Chart.cross_complete (x := x) (c := c) hw hν hpos
  exact hb.membership (x := x) (c := c) (a := A) (h := |u|+1) hw hν hpos hα hr

theorem inclusion (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ) :
    Inclusion φ W u := by
  obtain ⟨Q,⟨V⟩⟩ := countable_white_noise W
  intro x c ν hw hν hpos
  simp_rw [Frame.law_eq_of_whiteNoiseLaw φ W V] at hν
  rw [(family φ W u).independent (family φ V u)]
  exact standard_membership φ V u x c ν hw hν hpos

theorem cluster_mass {ν : Law}
    (hw : Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hν : Tendsto (fun n => (x n).law φ W (c n)) atTop (𝓝 ν)) (hpos : 0 < score ν) :
    ∃! t, ν = laws φ W u t := by
  obtain ⟨t,ht⟩ := inclusion φ W u x c ν hw hν hpos
  refine ⟨t,ht,fun t' ht' => ?_⟩
  have he : criticalLaw φ W (u+correction φ) t' = criticalLaw φ W (u+correction φ) t := by
    simpa only [criticalLaw,corrected,add_sub_cancel_right] using ht'.symm.trans ht
  exact ((fixed_joint _ _ _ _).1.mp he).2

theorem one_comparison {θ : ℝ}
    (h : BoundedComparison φ ψ W (θ-correction φ)) :
    criticalLaw φ W θ = criticalLaw ψ W θ :=
  bounded_match (inclusion ψ W _) h

end Critical.Shape
