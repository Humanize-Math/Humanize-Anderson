import Critical.AnnulusFrozenRay
import Critical.MaskBoxes
import Critical.TransitFreezeTrigger

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance annulusFrozenBoxInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

variable {u : Screen.Change t}

private theorem split_level (b l : Sample Z) (ω : Z)
    (hr : l.ref.D = b.ref.D) {K : UnitTorusOperator}
    (hk : (l.V ω + u.U - b.V ω) + Screen.corr a t = K) (f : UnitTorusDomain) :
    Screen.level a (u.add (Screen.form (l.A ω))) t f =
      Screen.form (b.A ω) f + (⟪(f:UnitTorusL2),K f⟫_ℂ).re := by
  rw [← hk,Screen.level,Screen.Change.add,Screen.form,Screen.form,Sample.apply,Sample.apply,hr,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    inner_add_left,inner_add_left,inner_add_right,inner_sub_right,inner_add_right,
    ← inner_conj_symm (f:UnitTorusL2) (l.V ω f),← inner_conj_symm (f:UnitTorusL2) (b.V ω f),
    ← inner_conj_symm (f:UnitTorusL2) (Screen.corr a t f)]
  simp only [Complex.add_re,Complex.sub_re,Complex.conj_re]
  ring

theorem boxes (v : Width δ D) (hd : 0 < δ) (ht : 0 < t)
    (hw : v.B * Real.sqrt t ≤ w) (hu : w ≤ 1)
    (b l : Sample Z) (ω : Z) (hr : l.ref.D = b.ref.D)
    {G : KineticMatrix} (hG : matrixCube G (1/8)) (hg : b.ref.D = (matrixKinetic G hG).D)
    (hv : ∀ (χ : C(UnitTorus, ℂ)) f, b.V ω (torusMultiplication χ f) =
      torusMultiplication χ (b.V ω f))
    (hm : HasMoment ((l.V ω + u.U - b.V ω) + Screen.corr a t) D)
    (d : Density) (η : Z → C(UnitTorus, ℝ)) (F : Choice Z)
    (hk : u.K = Screen.multiplication (F.mask d (Real.sqrt_pos.mpr ht) η ω))
    (H : ℝ) (score : UnitTorus → ℝ)
    (hm₀ : ∀ x : ℝ, -1/8+1/64 ≤ j₀ x)
    (hm₁ : ∀ x ≤ 5*δ+δ/8, 1 ≤ second δ x + 1/64) {b' : RealAxis.HeatSymbol}
    (hc : ‖Screen.corr b' t - Screen.corr a t‖ ≤ δ/8/t)
    (hf : ∀ y, F.F ω y = decision H δ (score y)
      (Screen.rayleigh b' (Screen.form (l.A ω)) t (testing w y))) :
    Nonempty (Screen.Boxes u a (Screen.form (l.A ω)) δ) := by
  have he := (mul_le_mul_of_nonneg_right v.wide (Real.sqrt_nonneg t)).trans hw
  have hp := Real.sqrt_pos.mpr ht
  have hw' : 0 < w := (mul_pos (by norm_num : (0:ℝ) < 4) hp).trans_le he
  obtain ⟨p⟩ := v.patches hw' hu
  obtain ⟨k,hk'⟩ := hm
  have he' : (0:ℝ) < 1/64 := by norm_num
  exact ⟨{
    n := p.n
    θ := p.θ
    slope := v.C/w^2
    moment := D
    gradient := 6*(v.C/w^2)
    small := v.cost ht hw
    kernel := p.kernel k
    loc := Screen.form (b.A ω)
    decompose := split_level b l ω hr hk'
    localize := p.localize
    localized := p.localized
    kinetic := p.kinetic_sample b ω hG hg (fun j => hv (p.χ j))
    m := F.mask d hp η ω
    bounded := F.mask_range d hp η ω
    mask := hk
    enlarged := p.enlarged
    core := p.core
    centers := p.centers
    testing := testing w
    on_core := p.on_core
    core_meas := p.core_meas
    enlarged_meas := p.enlarged_meas
    separation := p.separation he
    inside := p.inside hw'.le
    trigger := Freeze.trigger F d hp η ω he' hm₀
    radius := p.radius he (d.support hp)
    second := (Freeze.raised F he').F ω
    v := fun q => if q < 5*δ then 1 else 0
    cutoff := fun _ h => if_pos h
    formula := by
      intro y
      let x := Screen.rayleigh b' (Screen.form (l.A ω)) t (testing w y)
      let z := Screen.rayleigh a (Screen.form (l.A ω)) t (testing w y)
      let r := (Freeze.raised F he').F ω y
      change r = r + (1-r)*(if z < 5*δ then 1 else 0)
      split_ifs with h
      · have hx := hm₁ x (low_ray a b' hd ht hc h)
        have hi : 0 ≤ first H (score y) := Real.smoothTransition.nonneg _
        have hy : 0 ≤ 1-second δ x := sub_nonneg.mpr (Real.smoothTransition.le_one _)
        have hr : r = 1 := by
          change min 1 (F.F ω y + 1/64) = 1
          rw [hf]
          apply min_eq_left
          change 1 ≤ first H (score y) + (1-first H (score y))*second δ x + 1/64
          linarith only [hx,mul_nonneg hi hy]
        rw [hr]; ring
      ring }⟩

end Critical.Shield.Frozen

