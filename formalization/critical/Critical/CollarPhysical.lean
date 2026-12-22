import Critical.CollarLayer
import Critical.DecaySupportFlow
import Critical.MaskFits

/-! The truncated heat corrections satisfy the finite propagation
assumption at the half time. The entire sequence shares a fixed
conjugation constant. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open Seed
open scoped ContinuousMap
variable {Z : Type} [MeasurableSpace Z] {n β N τ : ℝ} {s : Setup β}
  (p : Paint Z) (r : Mesh s N τ) (hn : 0 < n) (d : Sample Z)

theorem layer_speed (j : ℕ) (hj : j < r.k) (x : Cells.Mask ((p.flow r hn).cells j))
    (ω : Z) {G : KineticMatrix} (hG : matrixCube G (1/8))
    (h₀ : d.ref.D = (matrixKinetic G hG).D)
    (V : C(UnitTorus,ℂ)) (he : d.V ω = -torusMultiplication V) :
    speed (Real.sqrt (r.t (j+1)/2)) ((((p.flow r hn).layer d j).sample x).A ω) := by
  intro q hq a b hab u v hu hv
  have ht := half_pos (r.pos (j+1))
  have hs : Decay.Separate q (Real.sqrt (r.t (j+1)/2)) a b u v :=
    ⟨Real.sqrt_pos.mpr ht,hq,hab,hu,hv⟩
  apply hs.sample p r hn d ω j hj (by rw [Real.sq_sqrt ht.le]; ring) x hG h₀
  rw [he,ContinuousLinearMap.neg_apply,inner_neg_left,hs.pointwise V,neg_zero]

def uniformCost := 64*Real.exp 4

theorem cost_bound {B : ℝ} (fit : Shield.Fits s N n B)
    (j : ℕ) (hj : j < r.k) :
    ((j+1:ℕ):ℝ)*Decay.fee s.M n ≤ uniformCost := by
  have hh := s.nonneg
  have hl := (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hj).trans r.count)
    (by positivity : 0 ≤ 64*s.M/n^2)).trans fit.loss
  refine le_trans (b := ((j+1:ℕ):ℝ)*(64*s.M/n^2)*uniformCost) ?_
    (mul_le_of_le_one_left (by unfold uniformCost; positivity) hl)
  exact le_of_eq (by unfold uniformCost Decay.fee; ring)

theorem local_initial (V : C(UnitTorus,ℂ)) (w : ℝ) :
    Decay.Prepared (-torusMultiplication V) w 0 := by
  apply Decay.Prepared.locality
  intro ψ v
  let χ := unitTorusExponentialWeight ψ
  have he : torusMultiplication V * torusMultiplication χ =
      torusMultiplication χ * torusMultiplication V := by
    rw [torusMultiplication_mul_eq,torusMultiplication_mul_eq,mul_comm V χ]
  rw [ContinuousLinearMap.neg_apply,ContinuousLinearMap.neg_apply,map_neg]
  exact congrArg Neg.neg (DFunLike.congr_fun he v)

theorem physical {B : ℝ} (fit : Shield.Fits s N n B)
    (hn' : 2 ≤ n) (j : ℕ) (hj : j < r.k) (x : Cells.Mask ((p.flow r hn).cells j))
    (ω : Z) {G : KineticMatrix} (hG : matrixCube G (1/8))
    (h₀ : d.ref.D = (matrixKinetic G hG).D)
    (href : (((p.flow r hn).layer d j).sample x).ref = d.ref)
    (V : C(UnitTorus,ℂ)) (he : d.V ω = -torusMultiplication V)
    {D Y : ℝ} (h : Run ((p.flow r hn).layer d) ω r.k D s.δ Y) :
    let b := ((p.flow r hn).layer d j).sample x
    let w := Real.sqrt (r.t (j+1)/2)
    Ready hG b ω w uniformCost s.δ ∧ speed w (b.A ω) :=
  ⟨layer_ready p r hn d hn' j hj x ω hG ((congrArg Kinetic.D href).trans h₀)
    (by rw [he]; exact local_initial _ _) (cost_bound r fit j hj) h,
    layer_speed p r hn d j hj x ω hG h₀ V he⟩

end Critical.Collar
