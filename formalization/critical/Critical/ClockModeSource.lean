import Critical.ClockModeLeg

/-! The projected covariance source measured against the actual running field. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}




open Return.Difference


variable {t : ℝ}





open Quadrature

def kineticSpeed (r : v.Retained) (j : ℕ) (t : ℝ) :=
  matrix (fun k => L r j k t)

def shape (G : KineticMatrix) (t : ℝ) (k l : Grid 4) :=
  2*(1-cutoff (arg G t l))+2*(1-cutoff (arg G t k))+
  2*halfJ (arg G t (l+k))+halfJ (arg G t (l-k))

def shapeSpeed (G : KineticMatrix) (t : ℝ) (k l : Grid 4) :=
  4*(cutoff (arg G t l) - Real.exp (-(arg G t l)))+
  4*(cutoff (arg G t k) - Real.exp (-(arg G t k)))+
  4*(cutoff (arg G t (l+k)/2)-1)+2*(cutoff (arg G t (l-k)/2)-1)

def tiltSpeed (G D H : KineticMatrix) (t : ℝ) (k : Grid 4) :=
  arg H t k*cutoff (arg G t k)+2*arg D t k*Real.exp (-(arg G t k))

def directSpeed (r : v.Retained) (j : ℕ) (G : KineticMatrix) (t : ℝ) (k l : Grid 4) :=
  flux r j t / Real.sqrt G.det * κ * shape G (radiusTime t) k l +
  B r j G t * κ * shapeSpeed G (radiusTime t) k l -
  2*tiltSpeed G (shift r j t) (kineticSpeed r j t) (radiusTime t) l -
  2*tiltSpeed G (shift r j t) (kineticSpeed r j t) (radiusTime t) k

def pairSource (r : v.Retained) (j : ℕ) (G : KineticMatrix) (t : ℝ) (k l : Grid 4) :=
  slopePair r j t k l - directSpeed r j G t k l

theorem shape_deriv (G : KineticMatrix) (k l : Grid 4) (t : ℝ) :
    HasDerivAt (fun u => shape G (radiusTime u) k l)
      (shapeSpeed G (radiusTime t) k l) t := by
  have he (m) := ((cutoff_deriv (axisValue G m) t).const_sub 1).const_mul 2
  have hj (m) := halfJ_deriv (axisValue G m) t
  convert (((he l).add (he k)).add ((hj (l+k)).const_mul 2)).add (hj (l-k)) using 1
  unfold shapeSpeed arg axisValue
  ring

namespace Valid
variable [IsProbabilityMeasure μ] (h : Valid r j)
include h
local notation "I" => Icc (r.logRadius j) (r.logRadius (j+1))
local notation "I'" => Ioo (r.logRadius j) (r.logRadius (j+1))

theorem kinetic_derivative (k : Grid 4) (ht : t ∈ I') :
    HasDerivAt (fun u => axisValue (shift r j u) k) (axisValue (kineticSpeed r j t) k) t := by
  have hd (i q : Fin 4) : HasDerivAt (fun s => diff (fun m => M r j m s) i q)
      (diff (fun m => L r j m t) i q) t :=
    ((h.avg 0 ht).sub (((h.avg (direction i q) ht).add
      (h.avg (-(direction i q)) ht)).div_const 2)).div_const unit
  have he (i q : Fin 4) : HasDerivAt (fun u => shift r j u i q)
      (kineticSpeed r j t i q) t := by
    by_cases h : i = q
    · simp only [shift,kineticSpeed,matrix,Matrix.of_apply,Critical.Coordinates.extract,if_pos h]
      exact hd i i
    · simp only [shift,kineticSpeed,matrix,Matrix.of_apply,Critical.Coordinates.extract,if_neg h]
      exact (((hd i q).sub (hd i i)).sub (hd q q)).div_const 2
  simp only [axisValue,matrixForm]
  exact HasDerivAt.sum (u := Finset.univ) (A := fun i s =>
    ∑ q, shift r j s i q*periodicFrequency 1 k i*periodicFrequency 1 k q)
    (fun i _ => HasDerivAt.sum (u := Finset.univ) (A := fun q s =>
      shift r j s i q*periodicFrequency 1 k i*periodicFrequency 1 k q)
      (fun q _ => ((he i q).mul_const _).mul_const _))

theorem tilt_derivative (G : KineticMatrix) (k : Grid 4) (ht : t ∈ I') :
    HasDerivAt (fun u => arg (shift r j u) (radiusTime u) k*cutoff (arg G (radiusTime u) k))
      (tiltSpeed G (shift r j t) (kineticSpeed r j t) (radiusTime t) k) t := by
  convert ((Mass.radius_deriv t).mul (h.kinetic_derivative k ht)).mul
    (cutoff_deriv (axisValue G k) t) using 1
  unfold tiltSpeed arg axisValue
  ring

theorem direct_derivative (G : KineticMatrix) (k l : Grid 4) (ht : t ∈ I') :
    HasDerivAt (fun u => direct G (shift r j u) (radiusTime u) (B r j G u) k l)
      (directSpeed r j G t k l) t := by
  have he := (((h.flux_deriv ht).div_const (Real.sqrt G.det)).mul_const κ).mul
    (shape_deriv G k l t)
  convert (((he.const_add 1).sub ((h.tilt_derivative G l ht).const_mul 2)).sub
    ((h.tilt_derivative G k ht).const_mul 2)) using 1
  · funext u
    unfold direct B shape
    ring

theorem source_deriv (G : KineticMatrix) (k l : Grid 4) (ht : t ∈ I')
    (hp : 0 < r.profile j t) :
    HasDerivAt (fun u => Backward.covarianceDefect r j G u k l) (pairSource r j G t k l) t :=
  (h.axis_deriv k l ht hp).sub (h.direct_derivative G k l ht)

end Valid
end Critical.TwoLoop.Physical

