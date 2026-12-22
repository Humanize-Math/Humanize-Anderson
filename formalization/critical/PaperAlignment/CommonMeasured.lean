import PaperAlignment.CommonMeasure
import PaperAlignment.CommonDisplacement

/-! Common radius, counterterms and a changed measurement matrix. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}


theorem reference_value (hy : Solution a i t y) (p : Reference y) (hp : p.heat = y.a) :
    p.scaledMass (supply P) = heightAt a P i t := by
  rw [hy.scalar P,Reference.scaledMass]
  simp_rw [p.physical_value hp hy.unit]
  rw [integral_const_mul,←hy.time]
  rfl

theorem CommonScalars.new_measure {A : ℝ} (h : CommonScalars W φ m B A J η M)
    {x' : Trajectory.Body}
    (hx : Trajectory.Body.Safe β J M x) (hx' : Trajectory.Body.Safe β J M x') (he : x.2 = x'.2)
    (ha : StripChoice W φ m B M x a) (hb : StripChoice W φ m B M x' b)
    (hi : Face a t i) (hj : Face b t j) (ht : t ≤ -β*M) (ht' : t ≤ -(η*M)/2)
    (hc : StrictPrefix a P i t A) (hc' : StrictPrefix b P j t A) :
    ∃ (y z : Contact (Space Ω) β), Solution a i t y ∧ Solution b j t z ∧
      ScalarGap P a b i j t |x.1-x'.1| η M y z ∧
      ∃ (p : Reference y) (p' : Reference z), p.heat = y.a ∧ p'.heat = z.a ∧
        p.G = p'.G ∧ ∀ (r : Reference z) (ε : ℝ), 0 ≤ ε →
          (∀ i j, |p.G i j - r.G i j| ≤ ε) →
          |p.scaledMass (supply P) - r.scaledMass (supply P)| ≤
            commonError t (2/β) |x.1-x'.1| η M + (2048/β^2)*ε := by
  obtain ⟨y,z,hy,hz,_,_,hg⟩ := h.2 x x' a b t i j hx hx' he ha hb hi hj ht ht' hc hc'
  obtain ⟨s⟩ := h.1
  let d := record s.pos x
  let H := matrixCube_of_upper d.symm d.cube
  have hy' : y.a = matrixHeat d.G H := hy.symbol.trans (ha.origin s).1
  have hz' : z.a = matrixHeat d.G H :=
    hz.symbol.trans ((ha.pair hb s hx hx' he).symbol.symm.trans (ha.origin s).1)
  have hc : ∀ i j, |d.G i j - d.G i j| ≤ β/256 := by
    intro i j
    rw [sub_self,abs_zero]
    exact div_nonneg q.beta.le (by norm_num)
  let p : Reference y := ⟨d.G,H,d.G,H,hy',hc⟩
  let p' : Reference z := ⟨d.G,H,d.G,H,hz',hc⟩
  refine ⟨y,z,hy,hz,hg,p,p',hy'.symm,hz'.symm,rfl,?_⟩
  intro r ε hε hr
  refine (abs_sub_le _ (p'.scaledMass (supply P)) _).trans
    (add_le_add ?_ (p'.mass_change r (supply P) hz.short hε hr))
  rw [reference_value hy p hy'.symm,reference_value hz p' hz'.symm]
  exact hg.height

#print axioms CommonScalars.new_measure
end Critical.Shield.Reset
