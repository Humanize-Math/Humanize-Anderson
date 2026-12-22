import Critical.ShortCubicMatch
import Critical.AlarmPairTransfer

/-! The six exterior endpoint factors smooth independently. The
middle connector can be kept at any fixed time while this is done. -/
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





open PairHeat
variable {x y d : ℝ} (t : ℝ) (z : Record.Box)

def coloring (s : Pair) (q i : Fin 3) (k : Fin 3 × Bool) :=
  if k.1 = q then (if k.2 then s.2 else s.1) else if k.1 = i then s.1 else s.2

theorem color_eq (x : ℝ) (s : Pair) (p : Vertices) :
    sumPattern x p s =
      six (fun q i _ => PairHeat.channel (radiusTime x/16) p (coloring s q i)) := by
  simp [sumPattern,six,pattern,leaves,PairHeat.channel,Fintype.prod_prod_type,Fin.prod_univ_three,
    Fintype.prod_bool,wick,coloring]
  ring

theorem channel_pair (hd : 0 < d) (he : d+radiusTime x/16 = radiusTime y/16) (p r : Vertices) :
    (∫ u, PairHeat.channel d p u * PairHeat.channel (radiusTime x/16) u r) = PairHeat.channel (radiusTime y/16) p r := by
  have ha (p q : UnitTorus) : (∫ u, torusHeatKernel 1 d (p,u) *
      torusHeatKernel 1 (radiusTime x/16) (u,q)) = torusHeatKernel 1 (radiusTime y/16) (p,q) := by
    have hh := congrArg Complex.ofReal (compactTorusHeat4_semigroup 1 hd (peeling x) p q)
    rw [← integral_complex_ofReal,he] at hh
    simpa only [torusHeatKernel,Complex.ofReal_mul] using hh
  let f (i : Fin 3 × Bool) (v : UnitTorus) :=
    torusHeatKernel 1 d (p i,v) * torusHeatKernel 1 (radiusTime x/16) (v,r i)
  simp only [PairHeat.channel,← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod _ f]
  simp only [f,ha]

theorem sum_sent (hd : 0 < d) (he : d+radiusTime x/16 = radiusTime y/16) (p : Vertices)
    (s : Pair) :
    (∫ u, PairHeat.channel d p u * sumPattern x u s) = sumPattern y p s := by
  letI : BorelSpace Vertices := ends_borel
  let F (q i _ : Fin 3) (u : Vertices) := PairHeat.channel d p u * PairHeat.channel (radiusTime x/16) u (coloring s q i)
  have hc (q i j : Fin 3) : Integrable (F q i j) volume := by
    have hu : Continuous (fun u : Vertices => (u,coloring s q i)) :=
      continuous_id.prodMk continuous_const
    exact ((channel_second hd p).mul ((channel_cont (peeling x)).comp hu)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h (u) : PairHeat.channel d p u * sumPattern x u s = six (fun q i j => F q i j u) := by
    simp only [color_eq,F,six,mul_add]
  simp_rw [h]
  rw [six_integral F hc,color_eq]
  simp only [F,channel_pair hd he]

theorem output_sent (hd : 0 < d) (he : d+radiusTime x/16 = radiusTime y/16) :
    sent d (output (HeatVectors.a z) x t) = output (HeatVectors.a z) y t := by
  letI : BorelSpace Vertices := ends_borel
  letI := HeatVectors.finite_green (Real.exp_pos t) z
  funext p
  have hi := (((channel_second hd p).comp continuous_fst).mul (sum_cont x)).integrable_of_hasCompactSupport
    (μ := (volume : Measure Vertices).prod (HeatVectors.green (Real.exp_pos t) z))
      (HasCompactSupport.of_compactSpace _)
  simp only [sent,green_output,mul_left_comm _ ((Real.exp t ^ 2 : ℝ):ℂ)]
  rw [integral_const_mul]
  apply congrArg (((Real.exp t ^ 2 : ℝ):ℂ) * ·)
  simp_rw [← integral_const_mul]
  have hi' : Integrable (uncurry (fun u s => PairHeat.channel d p u * sumPattern x u s))
      ((volume : Measure Vertices).prod (HeatVectors.green (Real.exp_pos t) z)) := hi
  rw [integral_integral_swap hi']
  simp_rw [sum_sent hd he]

end Critical.Shield.Alarm.Mass.Force.Mean.Tree
