import Critical.AlarmWeight
import Critical.AlarmMassState

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 220000
set_option maxRecDepth 2200

open Readout Modes Decay

variable {δ B : ℝ} {a : RealAxis.HeatSymbol} {d : Kinetic}

private theorem choose_cross_slope {A β U : ℝ} (hd : 0 < δ) (hA : 0 ≤ A) (hβ : 0 < β)
    (hu : 0 ≤ U) : ∃ κ : ℝ, 0 < κ ∧ 4*A*κ ≤ min β 1 ∧ (A*κ)^2*U ≤ δ/2 := by
  let c := min β 1 / (4*A+1)
  let d := Real.sqrt (δ/(2*(A^2*U+1)))
  let κ := min c d
  have hc : 0 < c := by unfold c; positivity
  have hs : 0 < d := by unfold d; positivity
  have hk : 0 < κ := lt_min hc hs
  have he : κ*(4*A+1) ≤ min β 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_left c d)
  have hl := pow_le_pow_left₀ hk.le (min_le_right c d) 2
  rw [show d^2 = δ/(2*(A^2*U+1)) from Real.sq_sqrt (by positivity)] at hl
  have hm := (le_div_iff₀ (by positivity)).mp hl
  exact ⟨κ,hk,by linarith only [he,hk],by nlinarith only [hm,sq_nonneg κ]⟩


theorem cross_transfer (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G F : KineticMatrix} (hG : matrixCube G (1/8)) (hF : matrixCube F (1/8))
        (p : Medium (matrixHeat F hF) (matrixKinetic G hG) (w^2) δ),
        Prepared p.U w B → p.Transfer w κ := by
  obtain ⟨A,hA,hg⟩ := shell_gauge
  obtain ⟨b,M,hb,hM,he⟩ := matrix_cost
  obtain ⟨κ,hκ,h₁,h₂⟩ := choose_cross_slope hd hA hb (by positivity : 0 ≤ 6+B+M)
  refine ⟨κ,hκ,?_⟩
  intro w hw hu hπ G F hG hF p hv z R u
  let k := A*κ/w
  let ψ := shell z w κ R
  let a := matrixHeat F hF
  let T := (matrixKinetic G hG).D + p.U.toLinearMap.comp UnitTorusDomain.subtype
  have hψ : Gauge ψ k := hg z hw hκ.le R
  have hh : 4*k*w ≤ min b 1 := by
    rw [show 4*k*w = 4*A*κ by unfold k; field_simp; ring]
    exact h₁
  have hid := kinetic hG hψ.smooth hψ.nonneg hψ.jet
  have hc : Error T ψ (6*k^2+k^2*B) :=
    hid.add (hv hψ (hh.trans (min_le_right _ _))) p.symm (fun _ => rfl)
  have hs (x y : UnitTorusL2) :
      ⟪Screen.corr a (w^2) x,y⟫_ℂ = ⟪x,Screen.corr a (w^2) y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,LocalAverage.corr_self]
  have h := hc.add (he hF hw hu hπ hψ (hh.trans (min_le_left _ _))) hs
    (Local.op_apply a T (w^2))
  have herr : Error (Local.op a T (w^2)) ψ (δ/2/w^2) := by
    apply h.mono
    rw [show 6*k^2+k^2*B+k^2*M = ((A*κ)^2*(6+B+M))/w^2 by unfold k; ring]
    exact div_le_div_of_nonneg_right h₂ (sq_nonneg _)
  have hgap (x : UnitTorusDomain) : δ/w^2 * ‖(x:UnitTorusL2)‖^2 ≤
      (⟪Local.op a T (w^2) x,(x:UnitTorusL2)⟫_ℂ).re := by
    have hg' := p.step.lower x
    rw [level_eq,Screen.mass] at hg'
    exact hg'
  have hi := div_lt_div_of_pos_right (half_lt_self hd) (sq_pos_of_pos hw)
  have hp := Decay.weighted p.step.eqn hgap hi hψ.smooth herr u
  rw [show (δ/w^2-δ/2/w^2)⁻¹ = 2/δ*w^2 by
    rw [← sub_div,show δ-δ/2 = δ/2 by ring,inv_div]; ring] at hp
  exact hp

end Critical.Shield.Alarm

namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Decay Modes Set
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 180000

variable {w δ κ M K R : ℝ} {a : RealAxis.HeatSymbol} {d : Kinetic}
    {p q : Medium a d (w^2) δ} {x : UnitTorus}
    {G F : KineticMatrix} {hF : matrixCube F (1/8)} {hG : matrixCube G (1/8)}

theorem cross_diagonal (hG : matrixCube G (1/8)) (hF : matrixCube F (1/8)) (hw : 0 < w) :
    diagonal (matrixHeat F hF) (matrixKinetic G hG) (w^2) (Stay.wave 0) =
      ((1+correctionSymbol (w^2) 1 : ℝ):ℂ) • unitVector := by
  have he : matrixSymbol G 0 = matrixSymbol F 0 := by simp [matrixSymbol,matrixForm,periodicFrequency]
  rw [← diagonal_unit hF hw,diagonal,diagonal,matrixKinetic_eq_heat,matrixKinetic_eq_heat,
    Stay.D_wave,Stay.D_wave,he]

theorem cross_state_local (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ) (hk : 0 < κ)
    {p : Medium (matrixHeat F hF) (matrixKinetic G hG) (w^2) δ}
    (ht : p.Transfer w κ) (b : Cover w) (x : UnitTorus) (C : ℝ) :
    ballNorm x (C*w) (p.state unitVector) ≤ w^2 * greenCost δ κ C * 32 := by
  rw [show p.state unitVector = _ from p.solve (Stay.wave 0)]
  have hdg : diagonal (matrixHeat F hF) (matrixKinetic G hG) (w^2) (Stay.wave 0) =
      diagonal (matrixHeat F hF) (matrixKinetic F hF) (w^2) (Stay.wave 0) :=
    (cross_diagonal hG hF hw).trans (diagonal_unit hF hw).symm
  rw [hdg]
  exact ball_uniform hw hu hd hk ht b (by norm_num : (0:ℝ) ≤ 32)
    (diagonal_local hF hw hu b) x C

theorem cross_impact (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ) (hk : 0 < κ)
    {p q : Medium (matrixHeat F hF) (matrixKinetic G hG) (w^2) δ}
    (hp : p.Transfer w κ) (hq : q.Transfer w κ) (b : Cover w) (i : Fin b.n)
    (hm : 0 ≤ M) (hΔ : ‖p.U-q.U‖ ≤ M/w^2)
    (ht : ∀ u, Inside u (b.center i) w → Inside ((p.U-q.U) u) (b.center i) (2*w)) :
    Impact b i p q M (stateCost δ κ) := by
  refine ⟨hw,hm,stateCost_nonneg hd _,hΔ,ht,?_,?_⟩
  · have hh := cross_state_local hw hu hd hk hq b (b.center i) 1
    rw [one_mul] at hh
    refine ((slice_ball b i _).trans hh).trans ?_
    unfold stateCost
    linarith only [mul_nonneg (sq_nonneg w) (greenCost_nonneg hd κ 2)]
  · refine (cross_state_local hw hu hd hk hp b (b.center i) 2).trans ?_
    unfold stateCost
    linarith only [mul_nonneg (sq_nonneg w) (greenCost_nonneg hd κ 1)]

end Critical.Shield.Alarm.Mass
