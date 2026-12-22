import Critical.MaskConvolution
import Critical.MaskKineticSeed
import Critical.MaskMoments

/-! Reconstruction of all the local box data. The local energy is
always the original clipped form. Both the earlier corrections and the
current one belong to the integral operator in IMS. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout
open scoped FixedMass InnerProductSpace ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

structure Width (δ D : ℝ) where
  B : ℝ
  wide : 4 ≤ B
  C : ℝ
  patches : ∀ {w : ℝ}, 0 < w → w ≤ 1 → Nonempty (Partition w C)
  cost : ∀ {t w : ℝ}, 0 < t → B * Real.sqrt t ≤ w →
      6*(C/w^2)+(C/w^2)*D/2 ≤ δ/t

theorem Width.exists {δ D : ℝ} (hd : 0 < δ) (hD : 0 ≤ D) : Nonempty (Width δ D) := by
  obtain ⟨C,hC,hp⟩ := partition
  obtain ⟨B,hB,h⟩ := width hd hC hD
  exact ⟨⟨B,hB,C,hp,h⟩⟩

variable {Z : Type} [MeasurableSpace Z] {t w δ D : ℝ}
  {a : RealAxis.HeatSymbol} {u : Screen.Change t}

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

theorem Width.boxes (v : Width δ D) (hd : 0 < δ) (ht : 0 < t)
    (hw : v.B * Real.sqrt t ≤ w) (hu : w ≤ 1)
    (b l : Sample Z) (ω : Z) (hr : l.ref.D = b.ref.D)
    {G : KineticMatrix} (hG : matrixCube G (1/8)) (hg : b.ref.D = (matrixKinetic G hG).D)
    (hv : ∀ (χ : C(UnitTorus, ℂ)) f, b.V ω (torusMultiplication χ f) =
      torusMultiplication χ (b.V ω f))
    (hm : HasMoment ((l.V ω + u.U - b.V ω) + Screen.corr a t) D)
    (d : Density) (η : Z → C(UnitTorus, ℝ)) (F : Choice Z)
    (hk : u.K = Screen.multiplication (F.mask d (Real.sqrt_pos.mpr ht) η ω))
    (H : ℝ) (score : UnitTorus → ℝ)
    (hf : ∀ y, F.F ω y = decision H δ (score y)
      (Screen.rayleigh a (Screen.form (l.A ω)) t (testing w y))) :
    Nonempty (Screen.Boxes u a (Screen.form (l.A ω)) δ) := by
  have he := (mul_le_mul_of_nonneg_right v.wide (Real.sqrt_nonneg t)).trans hw
  have hp := Real.sqrt_pos.mpr ht
  have hw' : 0 < w := (mul_pos (by norm_num : (0:ℝ) < 4) hp).trans_le he
  obtain ⟨p⟩ := v.patches hw' hu
  obtain ⟨k,hk'⟩ := hm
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
    trigger := F.trigger d hp η ω
    radius := p.radius he (d.support hp)
    second := fun y => first H (score y)
    v := second δ
    cutoff := fun _ h => second_on hd h.le
    formula := hf }⟩

end Critical.Shield
