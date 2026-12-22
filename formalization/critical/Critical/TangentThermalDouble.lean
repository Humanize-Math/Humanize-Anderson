import Critical.TangentStartTransfer

/-! A resolvent estimate on every capped radial weight, for every
anisotropic matrix in the kinetic cube. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 2200

open Readout Modes Decay

variable {δ B : ℝ} {a : RealAxis.HeatSymbol} {d : Kinetic}

private theorem choose_slope_short {A β U : ℝ} (hd : 0 < δ) (hA : 0 ≤ A) (hβ : 0 < β)
    (hu : 0 ≤ U) : ∃ κ : ℝ, 0 < κ ∧ 4*A*κ ≤ min β (1/2) ∧ (A*κ)^2*U ≤ δ/2 := by
  let c := min β (1/2) / (4*A+1)
  let d := Real.sqrt (δ/(2*(A^2*U+1)))
  let κ := min c d
  have hc : 0 < c := by unfold c; positivity
  have hs : 0 < d := by unfold d; positivity
  have hk : 0 < κ := lt_min hc hs
  have he : κ*(4*A+1) ≤ min β (1/2) :=
    (le_div_iff₀ (by positivity)).mp (min_le_left c d)
  have hl := pow_le_pow_left₀ hk.le (min_le_right c d) 2
  rw [show d^2 = δ/(2*(A^2*U+1)) from Real.sq_sqrt (by positivity)] at hl
  have hm := (le_div_iff₀ (by positivity)).mp hl
  exact ⟨κ,hk,by linarith only [he,hk],by nlinarith only [hm,sq_nonneg κ]⟩


theorem matrix_transfer_short (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
        (p : Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ),
        Prepared p.U (2*w) B → p.Transfer w κ := by
  obtain ⟨A,hA,hg⟩ := shell_gauge
  obtain ⟨b,M,hb,hM,he⟩ := matrix_cost
  obtain ⟨κ,hκ,h₁,h₂⟩ := choose_slope_short hd hA hb (by positivity : 0 ≤ 6+B+M)
  refine ⟨κ,hκ,?_⟩
  intro w hw hu hπ G hG p hv z R u
  let k := A*κ/w
  let ψ := shell z w κ R
  let a := matrixHeat G hG
  let T := (matrixKinetic G hG).D + p.U.toLinearMap.comp UnitTorusDomain.subtype
  have hψ : Gauge ψ k := hg z hw hκ.le R
  have hh : 4*k*w ≤ min b (1/2) := by
    rw [show 4*k*w = 4*A*κ by unfold k; field_simp; ring]
    exact h₁
  have hid := kinetic hG hψ.smooth hψ.nonneg hψ.jet
  have hc : Error T ψ (6*k^2+k^2*B) :=
    hid.add (hv hψ (by linarith only [hh.trans (min_le_right _ _)])) p.symm (fun _ => rfl)
  have hs (x y : UnitTorusL2) :
      ⟪Screen.corr a (w^2) x,y⟫_ℂ = ⟪x,Screen.corr a (w^2) y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,LocalAverage.corr_self]
  have h := hc.add (he hG hw hu hπ hψ (hh.trans (min_le_left _ _))) hs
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



namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartDoubleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartDoubleTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {v a b d t p c γ : ℝ}

open Ward Shield.RollingNoise.Six
open scoped NNReal ENNReal
local notation "ν" => (volume : Measure UnitTorus)


open Shield.Alarm Decay Residual
variable {w κ δ : ℝ}



theorem resolved_tail_short (hd : 0 < δ) (hb : 0 ≤ B) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧
    ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
    ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      (y : Contact Ω δ), y.a = matrixHeat G hG → y.S=w^2 →
      ∀ z, Prepared (y.b.V z) (2*w) B →
      ∀ x L, ‖resolved y x z - cut x (L*w) (resolved y x z)‖ ≤
        C*Real.exp (-(κ*L)) := by
  obtain ⟨κ,hk,hh⟩ := matrix_transfer_short hd hb
  obtain ⟨C,hC,h⟩ := shrink (Ω := Ω) (δ := δ) hk (show (0:ℝ) ≤ 2/δ by positivity)
  refine ⟨C,κ/6,hC,by positivity,?_⟩
  intro w hw hu hπ G hG y hy ht z hz
  exact h hw hu y ht (y.G z) (hh hw hu hπ hG (y.medium hG z hy ht) hz)

end Critical.Trajectory.FirstContact.Outer.Start


