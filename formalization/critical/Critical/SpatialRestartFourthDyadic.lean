import Critical.SpatialRestartFourthFourier
import Critical.SpatialRestartFourthGronwall
import Critical.SpatialCarry
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticDyadicFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

open RealAxis RealAxis.HeatSymbol Alarm.Mass
variable {G : KineticMatrix}

def Represents (G : KineticMatrix) (t : ℝ) (p : Heat) : Prop :=
  ∀ k, (p.rate:ℂ)*phi p.law k = (freeHeatSymbol t (matrixSymbol G k):ℂ)

theorem symbol_add (x y r : ℝ) :
    (freeHeatSymbol (x+y) r : ℂ) =
    (freeHeatSymbol x r : ℂ) * (freeHeatSymbol y r : ℂ) := by
  simp only [freeHeatSymbol,neg_add,add_mul,Real.exp_add,Complex.ofReal_mul]

theorem iter_push (p : Heat) (h : Represents G s p) (f : Field) (n : ℕ) (k : Grid 4) :
    coef (p.push^[n] f) k =
      (freeHeatSymbol (n*s) (matrixSymbol G k):ℂ)*coef f k := by
  induction n with
  | zero => simp [freeHeatSymbol]
  | succ n ih =>
    rw [Function.iterate_succ_apply',coef_push,h,ih,Nat.cast_succ,add_comm (n:ℝ),
      add_mul,one_mul,symbol_add,mul_assoc]

def reads (hG : matrixCube G (1/8)) (u : UV) (t : ℝ) (i : ℕ) : Field :=
  ⟨readHeat hG u t i, value_continuous hG (stage_pos t i) u⟩

theorem read_repr (hG : matrixCube G (1/8)) (u : UV) (t : ℝ) (i : ℕ) (k : Grid 4) :
    coef (reads hG u t i) k =
    (freeHeatSymbol (stage t i) (matrixSymbol G k):ℂ)*(torusOperatorFourierBasis 1).repr u k := by
  have he : l2 (reads hG u t i) = heat (matrixHeat G hG) (stage t i) u :=
    Lp.ext ((l2_ae _).trans (value_ae hG (stage_pos t i) u))
  rw [coef,he]
  exact heat_repr (matrixHeat G hG) (stage_pos t i) u k

theorem rescale_quarter (t : ℝ) (h : i ≤ n) :
    (↑((4:ℕ)^(n-i)):ℝ)*(3*quarterTime t n) = 3*quarterTime t i := by
  rw [quarterTime,quarterTime,Nat.cast_pow,Nat.cast_ofNat,
    show n+1 = n-i+(i+1) by omega,pow_add]
  field_simp
  ring

theorem stack_exists (hG : matrixCube G (1/8)) (t : ℝ) :
    ∃ P : ℕ → Heat, (∀ i, (P i).rate = Real.exp (-(3*quarterTime t i))) ∧
      ∀ u, Stack P (reads hG u t) := by
  have aux (i : ℕ) : ∃ p : Heat, p.rate = Real.exp (-(3*quarterTime t i)) ∧
      Represents G (3*quarterTime t i) p :=
    law_symbol hG (mul_nonneg (by norm_num) (quarter_pos _ _).le)
  choose P hP hp using aux
  refine ⟨P,hP,fun u => ⟨fun i => ?_,fun i n h => ?_⟩⟩
  · apply coef_ext
    intro k
    rw [coef_push,hp i,read_repr,read_repr,stage_eq t i,
      show 4*quarterTime t i = 3*quarterTime t i + stage t (i+1) from
        (show 4*quarterTime t i = 3*quarterTime t i + quarterTime t i by ring),
      symbol_add,mul_assoc]
  · funext f
    apply coef_ext
    intro k
    rw [coef_push,hp i,iter_push _ (hp n),rescale_quarter t h]

theorem read_balance (hG : matrixCube G (1/8)) (u : UV)
    (hε : 0 < ε) (he : 33000000*ε ≤ 1/2) (hr : 3*(Real.exp t)^2 ≤ ε)
    {B : ℝ} (hb : 0 ≤ B) (ht : mass (reads hG u t 1) ≤ B)
    (hd : ∀ j ≤ n, (∑ i ∈ Finset.range j, mass (diff (reads hG u t) i)) ≤
      B + ε^2*(∑ i ∈ Finset.range j, mass (reads hG u t (i+1)))) :
    mass (reads hG u t n) ≤ 33000000*B/ε*Real.exp (66000000*ε*n) := by
  obtain ⟨P,hP,h⟩ := stack_exists hG t
  refine (h u).balance hε he hb ht ?_ hd
  intro i _
  rw [hP,← Real.exp_nat_mul]
  have hx := Real.add_one_le_exp ((↑(4:ℕ):ℝ)* -(3*quarterTime t i))
  have hs := stage_le t i
  rw [stage_eq] at hs
  norm_num only [Nat.cast_ofNat] at hx ⊢
  linarith only [hx,hs,hr]

end Critical.Shield.Spatial.Quartic
