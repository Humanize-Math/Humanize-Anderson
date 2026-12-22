import PaperAlignment.ShapeSolveAccount
import Critical.TransitSensorWindow
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpRitzFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 820000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
open Critical.Shield.Frozen
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open TwoLoop.Return.FinitePart (segment)
open ShapeGauges
local notation "Shape₀" => Set.Icc (0:ℝ) 1

theorem sharedRitz {δ : ℝ} (hδ : 0 < δ) {b : ℝ} (hb : 0 < b) (K : ℝ) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
    ∀ {φ : UnitTorusMollifier} {β : ℝ} {q : Plan β}, q.setup.δ = δ → ∀ {m : Method q.setup} {A : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ}, j < s.grid.k → ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)),
        Above h.symbol (matrixHeat G hG) → let t := s.grid.t (j+1)
      let r := Real.sqrt t
      2*Real.pi*r ≤ 1 → m.Localized r b K →
      ∀ (z : ℕ → Ω) (x : UnitTorus) (i : Fin (m.probes r).m), let p := (m.probes r).p i x
      ‖p‖ ≤ K ∧ ∀ R : ℝ, Local.Ritz (matrixHeat G hG) (h.frozenLayer j z) t (C*Real.exp (-d*(R/r)))
        (testing R x) Set.univ p := by
  obtain ⟨α,D,hα,hD,hmat⟩ := Decay.matrix_cost
  have hd : 0 < 10*δ := mul_pos (by norm_num) hδ
  have hD' : 0 ≤ max heatCost D := hD.trans (le_max_right _ _)
  obtain ⟨C,d,hC,hd',hritz⟩ := Decay.ritz_uniform hd hD' hb hα K
  refine ⟨C,d,hC,hd',?_⟩
  intro φ β q he m A s w h j hj G hG hb₀ t r hπ hloc z x i p
  have hr : 0 < r := Real.sqrt_pos.mpr (s.grid.pos _)
  have hu : r ≤ 1 := Real.sqrt_le_one.mpr (s.grid.unit _ hj)
  have ht : r^2 = t := Real.sq_sqrt (s.grid.pos _).le
  have hp := hloc x i
  refine ⟨(weight_lower hr hu hb x p).trans hp,?_⟩
  intro R
  obtain ⟨H,hH,hH'⟩ := (isCompact_univ (X := UnitTorus)).isBounded.subset_closedBall_lt R x
  have htop : testing H x = Set.univ := Set.eq_univ_of_univ_subset hH'
  have hv : Decay.Prepared ((h.frozenStage j).V (restore W z)) r (max heatCost D) :=
    Decay.Prepared.mono (h.frozen_decay hj z hr ((s.grid.step j hj).1.trans_eq ht.symm))
      (le_max_left _ D)
  have ha : Decay.KernelCost (matrixHeat G hG) r α (max heatCost D) := by
    intro ψ κ hψ hκ
    exact (hmat hG hr hu hπ hψ hκ).mono
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))
  have hg : Screen.Lower (matrixHeat G hG) (Screen.form ((h.frozenStage j).A (restore W z))) (r^2)
      (10*q.setup.δ) := by rw [ht]; exact hb₀.lower (s.grid.pos _) (h.frozen_gap hj z)
  have hh := hritz hr hu (h.frozenStage j) (restore W z) h.cube (h.frozen_stage_principal j)
    hv (matrixHeat G hG) ha (he ▸ hg) x p hp R H
  rw [ht,htop,min_eq_left hH.le] at hh
  exact hh

private theorem shapeCompressionFactor {t γ M Z : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hg : 0 < γ)
    (hm : 0 ≤ M) (hz : 256 ≤ Z) (hm' : M ≤ Z) (htz : t⁻¹ ≤ Z) (hgz : γ⁻¹ ≤ Z)
    (v : Input) (D : UnitTorusOperator) (f : UnitTorusL2) (hf : ‖f‖^2 ≤ Z) :
    formPrice t γ M v D * (2+4*(‖f‖^2 * t/γ+1))/t ≤
      Z^7 * (‖kinetic v.2.1‖+‖D‖) := by
  let Y := ‖kinetic v.2.1‖+‖D‖
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hy : ‖kinetic v.2.1‖ ≤ Y := le_add_of_nonneg_right (norm_nonneg _)
  have hy' : ‖D‖ ≤ Y := le_add_of_nonneg_left (norm_nonneg _)
  have hz' : 1 ≤ Z := by linarith
  have hp := zero_lt_one.trans_le hz'
  have hz₂ : Z ≤ Z^2 := by nlinarith only [hz']
  have hu : t/γ ≤ Z := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul ht' hgz (by positivity) zero_le_one).trans_eq (one_mul _)
  have h₁ : formPrice t γ M v D ≤ Z^3*Y := by
    calc
      _ ≤ 8*Y*(1+Z*Z)+(128*Y*Z+Y)*Z := by
        unfold formPrice
        rw [div_eq_mul_inv (128*‖kinetic v.2.1‖)]
        gcongr
      _ = (8+136*Z^2+Z)*Y := by ring
      _ ≤ Z^3*Y := by
        gcongr
        linarith only [hz₂,hz',mul_le_mul_of_nonneg_right hz (sq_nonneg Z)]
  have h₂ : 2+4*(‖f‖^2*t/γ+1) ≤ Z^3 := by
    rw [mul_div_assoc]
    calc
      _ ≤ 2+4*(Z*Z+1) := by gcongr
      _ ≤ _ := by linarith only [hz₂,hz',mul_le_mul_of_nonneg_right hz (sq_nonneg Z)]
  rw [div_eq_mul_inv]
  refine (mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity))
    htz (by positivity) (by positivity)).trans_eq ?_
  unfold Y
  ring

theorem shapeCompressionPrice (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B K : ℝ) :
    ∀ᶠ A in atTop, ∀ (t₀ : Shape₀) {s : Gauge W (segment φ ψ t₀.1 t₀.2) m B A} {j : ℕ}, j < s.grid.k →
    ∀ (v : Input) (D : UnitTorusOperator) (f : UnitTorusL2), ‖f‖ ≤ K →
      let t := s.grid.t (j+1)
      let γ := 10*q.setup.δ
      formPrice t γ (q.setup.potential/s.startTime) v D * (2+4*(‖f‖^2 * t/γ+1))/t ≤
        Real.exp (56*A)*(‖kinetic v.2.1‖+‖D‖) := by
  filter_upwards [shape_account W φ ψ m B,eventually_ge_atTop ((10*q.setup.δ)⁻¹),eventually_ge_atTop (K^2)]
    with A ha hg hk t₀ s j hj v D f hf t γ
  let X := Real.exp (2*A)
  have hx : s.Account X := ha t₀ s
  have hu : X ≤ X^4 := le_self_pow₀ hx.one (by decide)
  have hA : A ≤ X^4 := (show A ≤ X by
    unfold X
    linarith only [s.pos,Real.add_one_le_exp (2*A)]).trans hu
  have ht : t⁻¹ ≤ X^4 := by
    rw [← one_div]
    exact ((one_div_le_one_div_of_le s.startTime_pos (s.grid.first _ hj)).trans hx.start).trans
      (pow_le_pow_right₀ hx.one (by decide))
  have hd : 0 < γ := mul_pos (by norm_num) q.setup.pos
  have he : (X^4)^7 = Real.exp (56*A) := by
    unfold X
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
    norm_num
    ring_nf
  rw [← he]
  exact shapeCompressionFactor (s.grid.pos _) (s.grid.unit _ hj) hd
    (div_nonneg q.setup.bound s.startTime_pos.le) (hx.large.trans hu) hx.spread ht
    (hg.trans hA) v D f ((pow_le_pow_left₀ (norm_nonneg _) hf _).trans (hk.trans hA))

private theorem shapeProjectionRadius {A τ t η d C H : ℝ} (hA : 2 ≤ A)
    (ht : 0 < t) (hτ' : τ ≤ 1) (hη : 0 ≤ η) (hd : 0 < d)
    (hC : 0 < C) (hC' : C ≤ A) (hl : (4*(η+56)+4)/d ≤ H) :
    C*Real.exp (-d*(H*(⌊A⌋₊:ℝ)*t/t))*τ < Real.exp (-(η+56)*A)^2 := by
  have hc : C < Real.exp A := by linarith only [hC',Real.add_one_le_exp A]
  have h₁ : A/2 ≤ (⌊A⌋₊:ℝ) := by linarith only [hA,Nat.lt_floor_add_one A]
  have h₂ : (4*(η+56)+4)*(A/2) ≤ H*d*(⌊A⌋₊:ℝ) :=
    mul_le_mul ((div_le_iff₀ hd).mp hl) h₁ (by linarith only [hA]) (by
      linarith only [hη,(div_le_iff₀ hd).mp hl])
  rw [mul_div_cancel_right₀ _ ht.ne']
  refine (mul_le_of_le_one_right (mul_pos hC (Real.exp_pos _)).le hτ').trans_lt ?_
  refine (mul_lt_mul_of_pos_right hc (Real.exp_pos _)).trans_le ?_
  rw [← Real.exp_add,← Real.exp_nat_mul,Real.exp_le_exp]
  norm_num
  linarith only [h₂,hA]


/-- Changing only the matrix used for screening leaves the physical insertion
unchanged when the right hand side is transformed by the resolvent identity. -/
theorem shapeProjection (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) {δ : ℝ} (hδ : 0 < δ) (B : ℝ) {b : ℝ} (hb : 0 < b)
    (K : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    ∃ L : ℝ, ∀ {β : ℝ} {q : Plan β}, q.setup.δ = δ → ∀ {m : Method q.setup}, L ≤ m.C → (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) →
    ∀ᶠ A in atTop, ∀ (t₀ : Shape₀) {s : Gauge W (segment φ ψ t₀.1 t₀.2) m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k) {G : KineticMatrix} (hG : matrixCube G (1/8))
      (ha : Above h.symbol (matrixHeat G hG)), let r := Real.sqrt (s.grid.t (j+1))
      ∀ (z : ℕ → Ω) (v : Input) (D : UnitTorusOperator) (x : UnitTorus)
        (i : Fin (m.probes r).m), let f := (m.probes r).p i x
          let p := Reference.adjusted h hj z ha f
          let c := h.frozenFace hj
          |Reference.slope h (matrixHeat G hG) j z v D (testing (m.C*(⌊A⌋₊:ℝ)*r) x) f -
            c.base^2*(⟪Shot.sandwich c z v.2.1 D p,p⟫_ℂ).re/s.grid.t (j+1)| ≤
        Real.exp (-η*A)*(‖kinetic v.2.1‖+‖D‖) := by
  obtain ⟨C,d,hC,hd,hh⟩ := sharedRitz (W := W) (B := B) hδ hb K
  refine ⟨(4*(η+56)+4)/d,?_⟩
  intro β q hq m hm hp
  have hπ : ∀ᶠ r in 𝓝[>] (0:ℝ), 2*Real.pi*r ≤ 1 :=
    (show ∀ᶠ r in 𝓝 (0:ℝ), 2*Real.pi*r ≤ 1 from
      (continuous_const.mul continuous_id).continuousAt.eventually
        (ge_mem_nhds (show (2*Real.pi)*(0:ℝ) < 1 by norm_num))).filter_mono nhdsWithin_le_nhds
  filter_upwards [meshes (hπ.and hp) q.setup,eventually_ge_atTop C,
    shapeCompressionPrice W φ ψ m B K] with A hA hC' ha t₀ s w h j hj G hG ha₀ r z v D x i f p c
  obtain ⟨h₁,h₂⟩ := hA s.grid j hj
  obtain ⟨h₃,h₄⟩ := hh hq h hj hG ha₀ h₁ h₂ z x i
  have hr : 0 < r := Real.sqrt_pos.mpr (s.grid.pos _)
  have he := shapeProjectionRadius (show 2 ≤ A by linarith only [s.large])
    hr (s.grid.unit _ hj) hη hd hC hC' hm
  let e := Real.exp (-(η+56)*A)
  have hu : e ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by linarith only [hη]) s.pos.le)
  refine (Reference.compression h hj z ha₀ v D f (by positivity) (Real.exp_pos _) hu he
    (h₄ (m.C*(⌊A⌋₊:ℝ)*r))).trans ?_
  rw [mul_div_right_comm]
  refine (mul_le_mul_of_nonneg_right (ha t₀ hj v D f h₃) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_right_comm,← Real.exp_add,show 56*A+ -(η+56)*A = -η*A by ring]

end Gauge
end Critical.Shield.Method.Vary
