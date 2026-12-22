import Critical.ClockQuarticMatrix

/-! The finite difference and the angular matrix commute with integration of a continuous profile. -/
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


namespace Character
open Quadrature Shield.Method


open Shield.Alarm.Mass.Force
variable [IsProbabilityMeasure μ]



namespace Quartic






abbrev Rel := Fin 1 → UnitTorus

structure Rep (a : ℝ) (f : Rel → ℝ) : Prop where
  cont : Continuous f
  eq : a = ∫ z, f z

namespace Rep
variable {f g : Rel → ℝ} {a b : ℝ}

theorem int (h : Rep a f) : Integrable f :=
  h.cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem sub (hf : Rep a f) (hg : Rep b g) : Rep (a-b) (fun z => f z-g z) :=
  ⟨hf.cont.sub hg.cont,by rw [integral_sub hf.int hg.int,hf.eq,hg.eq]⟩

theorem add (hf : Rep a f) (hg : Rep b g) : Rep (a+b) (fun z => f z+g z) :=
  ⟨hf.cont.add hg.cont,by rw [integral_add hf.int hg.int,hf.eq,hg.eq]⟩

theorem mul (hf : Rep a f) (b : ℝ) : Rep (a*b) (fun z => f z*b) :=
  ⟨hf.cont.mul continuous_const,by rw [integral_mul_const,hf.eq]⟩

theorem neg (hf : Rep a f) : Rep (-a) (fun z => -f z) :=
  ⟨hf.cont.neg,by rw [integral_neg,hf.eq]⟩

theorem div (hf : Rep a f) (b : ℝ) : Rep (a/b) (fun z => f z/b) :=
  ⟨hf.cont.div_const _,by rw [integral_div,hf.eq]⟩

theorem sum {v : Fin 4 → ℝ} {F : Fin 4 → Rel → ℝ} (h : ∀ i, Rep (v i) (F i)) :
    Rep (∑ i, v i) (fun z => ∑ i, F i z) := by
  refine ⟨continuous_finset_sum _ (fun i _ => (h i).cont),?_⟩
  rw [integral_finset_sum _ (fun i _ => (h i).int)]
  exact Finset.sum_congr rfl fun i _ => (h i).eq

end Rep

theorem extracted {v : Grid 4 → ℝ} {F : Rel → Grid 4 → ℝ}
    (h : ∀ k, Rep (v k) (fun z => F z k)) (k : Grid 4) :
    Rep (remove v k) (fun z => remove (F z) k) := by
  have hd (i j) : Rep (diff (fun k => -v k) i j) (fun z => diff (fun k => -F z k) i j) :=
    ((h 0).neg.sub (((h (direction i j)).neg.add (h (-(direction i j))).neg).div 2)).div unit
  have hm (i j) : Rep (matrix (fun k => -v k) i j)
      (fun z => matrix (fun k => -F z k) i j) := by
    simp only [matrix,Matrix.of_apply,Critical.Coordinates.extract]
    by_cases hij : i = j
    · simp only [if_pos hij]
      exact hd i i
    · simp only [if_neg hij]
      exact (((hd i j).sub (hd i i)).sub (hd j j)).div 2
  exact (h k).sub (Rep.sum (F:=fun i z => ∑ j, matrix (fun k => -F z k) i j *
    periodicFrequency 1 k i * periodicFrequency 1 k j)
    (fun i => Rep.sum (F:=fun j z => matrix (fun k => -F z k) i j *
      periodicFrequency 1 k i * periodicFrequency 1 k j)
      (fun j => ((hm i j).mul _).mul _)))

theorem remove_mul (f : Grid 4 → ℝ) (b : ℝ) (k : Grid 4) :
    remove (fun i => f i*b) k = remove f k*b := by
  have hh : matrix (fun i => -(f i*b)) = b • matrix (fun i => -f i) := by
    ext i j
    simp only [matrix,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Critical.Coordinates.extract,diff]
    split <;> ring
  simp only [remove,hh,axisValue,matrixForm,Matrix.smul_apply,smul_eq_mul,sub_mul,Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def symGap (v : Grid 4 → ℝ) (k : Grid 4) := v 0-(v k+v (-k))/2

theorem remove_gap {v : Grid 4 → ℝ} (he : ∀ k, v (-k) = v k) (k : Grid 4) :
    remove (symGap v) k = v 0 - v k - axisValue (matrix v) k := by
  have hm : matrix (fun i => -symGap v i) = matrix v := by
    ext i j
    simp only [matrix,Matrix.of_apply,Critical.Coordinates.extract,diff,symGap,he,neg_zero]
    split <;> ring
  rw [remove,hm,symGap,he,add_self_div_two]

variable {x : ℝ} {F : Rel → ℂ} {f : Grid 4 → ℝ}

def Models (x : ℝ) (f : Grid 4 → ℝ) (F : Rel → ℂ) : Prop :=
  ∀ k, Rep (symGap f k) (fun z => raw x z k * (F z).re)

theorem Models.sub {g : Grid 4 → ℝ} {H : Rel → ℂ} (h : Models x f F) (h' : Models x g H) :
    Models x (fun k => f k-g k) (fun z => F z-H z) := by
  intro k
  simp only [Complex.sub_re,mul_sub]
  rw [show symGap (fun k => f k-g k) k = symGap f k-symGap g k by unfold symGap;ring]
  exact (h k).sub (h' k)

theorem Models.bound (h : Models x f F) (he : ∀ k, f (-k) = f k) (k : Grid 4) :
    Rep (f 0 - f k - axisValue (matrix f) k) (fun z => remove (raw x z) k * (F z).re) := by
  have h₀ := extracted (F:=fun z i => raw x z i * (F z).re) h k
  simp only [remove_mul,remove_gap he] at h₀
  exact h₀

end Quartic
end Character
end Critical.TwoLoop.Physical
