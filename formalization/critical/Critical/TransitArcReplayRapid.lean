import Critical.TransitArcCellInverse
import Critical.ResidualFast

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcReplayRapidInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual

private theorem replay_slope {A β U : ℝ} (hd : 0 < δ) (hA : 0 ≤ A) (hβ : 0 < β)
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


theorem replay_rapid {B : ℝ} (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∀ {w t : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      t ≤ w^2 → ∀ {Ω : Type} [MeasurableSpace Ω] {G : KineticMatrix} (hG : matrixCube G (1/8))
      {d : Modes.Sample Ω} {a : Coordinates.Kinetic} (z : Ω),
      d.ref.D = (matrixKinetic G hG).D → Prepared (d.V z) w B →
      Secure d t a (t/δ) → Rapid (reaction d t a z) w C κ := by
  obtain ⟨A,hA,hg⟩ := shell_gauge
  obtain ⟨b,M,hb,hM,he⟩ := matrix_cost
  obtain ⟨κ,hκ,h₁,h₂⟩ := replay_slope hd hA hb (by positivity : 0 ≤ 6+B+M)
  refine ⟨fastCost (2/δ) κ,κ/6,by unfold fastCost; positivity,by positivity,?_⟩
  intro w t hw hu hπ ht Ω _ G hG d a z hD hv hs
  have ht' := hs.positive
  have h₃ := Real.sqrt_le_iff.mpr ⟨hw.le,ht⟩
  suffices hh : ∀ (y : UnitTorus) (R : ℝ) (u : E₀),
      ‖Decay.weight (Decay.shell y w κ R) (reaction d t a z u)‖ ≤
        2/δ*w^2*‖Decay.weight (Decay.shell y w κ R) u‖ from
    fun {_ _} hf => rapid hw hu hκ.le (by positivity) hh hf
  intro y R u
  let k := A*κ/w
  let ψ := Decay.shell y w κ R
  let T := addBounded (d.A z) (screen t a)
  have hk : 0 ≤ k := by unfold k; positivity
  have hψ : Decay.Gauge ψ k := hg y hw hκ.le R
  have hh : 4*k*w ≤ min b 1 := by
    rw [show 4*k*w = 4*A*κ by unfold k; field_simp; ring]
    exact h₁
  have hid := kinetic hG hψ.smooth hψ.nonneg hψ.jet
  rw [← hD] at hid
  have hc : Error (d.A z) ψ (6*k^2+k^2*B) :=
    hid.add (hv hψ (hh.trans (min_le_right _ _))) (d.symm z) (d.apply z)
  have hl : Cost (screen t a) ψ (k^2*M) := by
    have hπ' := (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 2*Real.pi)).trans hπ
    have h₄ := (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 4*k)).trans
      (hh.trans (min_le_left _ _))
    have hj := he (Trajectory.Body.cube (0,0,a) hs.small) (Real.sqrt_pos.mpr ht')
      (h₃.trans hu) hπ' hψ h₄
    rw [Real.sq_sqrt ht'.le,← screen_eq ht' hs.small] at hj
    exact hj
  have herr : Error T ψ (δ/2/w^2) := by
    apply (hc.add hl (screen_symmetric ht' hs.small) (show ∀ x : UnitTorusDomain,
      T x = d.A z x + screen t a (x:E₀) from fun _ => rfl)).mono
    rw [show 6*k^2+k^2*B+k^2*M = ((A*κ)^2*(6+B+M))/w^2 by unfold k; ring]
    exact div_le_div_of_nonneg_right h₂ (sq_nonneg _)
  have hgap (x : UnitTorusDomain) : δ/w^2 * ‖(x:E₀)‖^2 ≤
      (⟪T x,(x:E₀)⟫_ℂ).re := by
    refine le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hd.le ht' ht)
      (sq_nonneg _)) ?_
    rw [← inv_div,inv_mul_le_iff₀ hs.amount]
    exact hs.gap z x
  have hi := div_lt_div_of_pos_right (half_lt_self hd) (sq_pos_of_pos hw)
  have hp := Decay.weighted (hs.solve z).1 hgap hi hψ.smooth herr u
  rw [show (δ/w^2-δ/2/w^2)⁻¹ = 2/δ*w^2 by
    rw [← sub_div,show δ-δ/2 = δ/2 by ring,inv_div]; ring] at hp
  exact hp

end Critical.LinearFlow.Meter
