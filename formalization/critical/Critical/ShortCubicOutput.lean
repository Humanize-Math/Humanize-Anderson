import Critical.ShortCubicTable
import Critical.ShortAnchorCost

/-! The anisotropic short Green operator gives the same six-branch
density as the positive test measure used by the short observation. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.Tree
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 550000


local instance : OpensMeasurableSpace Pair := inferInstanceAs (OpensMeasurableSpace (UnitTorus × UnitTorus))
local instance : SecondCountableTopology Pair :=
  inferInstanceAs (SecondCountableTopology (UnitTorus × UnitTorus))
variable {G : KineticMatrix} {a : RealAxis.HeatSymbol} {x : ℝ}




open ShortAt ShortAt.Ordered
variable (z : Record.Box) (x t : ℝ)

def pattern (x : ℝ) (p : Vertices) (q i j : Fin 3) (s : Pair) : ℂ :=
  leaves x p q false {i} s.1 * leaves x p q true {j} s.2

theorem pattern_cont (q i j : Fin 3) :
    Continuous (uncurry (fun p => pattern x p q i j)) := by
  have hc (k : Fin 3 × Bool) (f : Vertices × Pair → UnitTorus) (hf : Continuous f) :
      Continuous (fun u : Vertices × Pair => wick x (u.1 k) (f u)) := by
    have hh : Continuous (fun u : Vertices × Pair => u.1 k - f u) := by fun_prop
    exact Complex.continuous_ofReal.comp ((uvCompactTorusHeat4_continuous (peeling x)).comp hh)
  have hl (b : Bool) (l : Fin 3) (f : Vertices × Pair → UnitTorus) (hf : Continuous f) :
      Continuous (fun u : Vertices × Pair => leaves x u.1 q b {l} (f u)) := by
    simp only [leaves,Finset.prod_singleton]
    exact (hc (q,b) f hf).mul ((hc (l,false) f hf).mul (hc (l,true) f hf))
  exact (hl false i _ continuous_snd.fst).mul (hl true j _ continuous_snd.snd)

theorem green_branch (p : Vertices) (q i j : Fin 3) :
    branch (Mass.green (HeatVectors.a z) (radiusTime t)) x p q i j =
      ((Real.exp t ^ 2 : ℝ):ℂ) *
        ∫ s, pattern x p q i j s ∂HeatVectors.green (Real.exp_pos t) z := by
  let f : C(UnitTorus,ℂ) := ⟨leaves x p q false {i},leaves_cont _ _ _ _ _⟩
  let g : C(UnitTorus,ℂ) := ⟨leaves x p q true {j},leaves_cont _ _ _ _ _⟩
  have h := (HeatVectors.green_measure (Real.exp_pos t) z).choose_spec.2 f g _ _
    (tip_ae x p q false {i}) (tip_ae x p q true {j})
  have he : Mass.green (HeatVectors.a z) (radiusTime t) =
      ((Real.exp t ^ 2 : ℝ):ℂ) • HeatVectors.K (Real.exp t) z := by
    rw [Mass.green,radiusTime,Real.sqrt_sq (Real.exp_pos t).le,HeatVectors.K,smul_smul,
      Complex.ofReal_inv,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)),one_smul]
  rw [branch,he,ContinuousLinearMap.smul_apply,inner_smul_right,h]
  refine congrArg (_ * ·) (integral_congr_ae ?_)
  filter_upwards with s
  exact congrArg (· * g s.2) (leaves_real x p q false {i} s.1)

def sumPattern (x : ℝ) (p : Vertices) (s : Pair) : ℂ := six (fun q i j => pattern x p q i j s)

theorem sum_cont : Continuous (uncurry (sumPattern x)) := by
  let h := pattern_cont x
  exact (((((h 0 1 2).add (h 0 2 1)).add (h 1 0 2)).add (h 1 2 0)).add (h 2 0 1)).add (h 2 1 0)

theorem green_output (p : Vertices) :
    output (HeatVectors.a z) x t p = ((Real.exp t ^ 2 : ℝ):ℂ) *
      ∫ s, sumPattern x p s ∂HeatVectors.green (Real.exp_pos t) z := by
  letI := HeatVectors.finite_green (Real.exp_pos t) z
  have hi (q i j : Fin 3) : Integrable (pattern x p q i j) (HeatVectors.green (Real.exp_pos t) z) :=
    (((leaves_cont x p q false {i}).comp continuous_fst).mul
      ((leaves_cont x p q true {j}).comp continuous_snd)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [output,table,show sumPattern x p = fun s => six (fun q i j => pattern x p q i j s) from rfl,
    six_integral _ hi]
  simp only [six,green_branch,mul_add]

end Critical.Shield.Alarm.Mass.Force.Mean.Tree
