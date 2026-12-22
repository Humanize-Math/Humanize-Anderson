import Critical.AnnulusFreeGradientTwinRegion
import Critical.AnnulusFreeGradientTwinTape
import Critical.AnnulusFreeGradientTwinRaw
import Critical.AnnulusFreeGradientTwinCost
import Critical.TangentSlotNearBase

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoTwinPlateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
open Even.Pieces Alarm.OffBall.Collar

local notation "slotTape" => m.restoredTape W φ h.data.i s.grid j

open Alarm.OffBall

open FreeSum Metric
local notation "Atom" => UnitTorus × UnitTorus

theorem spin_padding (hw : A ≤ -w.1) (hj : j < s.grid.k)
    {t : ℝ} (ht : t ∈ s.grid.arc j) (hl : -A ≤ t) :
    m.padding φ h.data.i s.grid j ≤ (2*φ.radius + 2*m.d.φ.radius)*Real.exp t := by
  let r := Real.exp t
  have hr : 0 < r := Real.exp_pos _
  have he : h.data.i.ε ≤ 2*r := by
    rw [show h.data.i.ε = Real.exp (-(-w.1)) from record_scale h.pos w.2.1]
    exact (Real.exp_le_exp.mpr ((neg_le_neg hw).trans hl)).trans
      (by change r ≤ 2*r; linarith only [hr])
  have hs : s.grid.t j ≤ r^2 := by
    have hu := (s.grid.onArc hj.le ht).before
    change s.grid.t j ≤ RealAxis.HeatSymbol.time (-t) at hu
    rwa [RealAxis.HeatSymbol.time,neg_neg] at hu
  have h₁ : s.grid.t (j+1) ≤ 2*r^2 :=
    (s.grid.step j hj).2.trans
      (mul_le_mul (by linarith only [q.setup.step,q.setup.small]) hs
        (s.grid.pos _).le (by norm_num))
  have h₂ : Real.sqrt (s.grid.t (j+1)) ≤ 2*r := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow]
    exact h₁.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
  have hφ := φ.radius_nonneg
  have hm := m.d.φ.radius_nonneg
  unfold Method.padding
  rw [add_mul]
  refine max_le ?_ ?_
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_right he hφ).trans_eq (by unfold r; ring)
  refine le_add_of_nonneg_of_le (by positivity) ?_
  exact (mul_le_mul_of_nonneg_right h₂ hm).trans_eq (by unfold r; ring)

variable [StandardBorelSpace Ω]

def TwinPlate (hj : j < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc j)
    (n : ℕ) (M K H κ : ℝ) : Prop :=
  let v := h.contact hj.le ht
  let hτ : 0 < v.S/16 := by linarith only [v.positive]
  let L := 256*(1+|M|)*Real.log A/(n:ℝ)
  let R := L/16
  let c := Real.exp (6*(κ/8)*(R/Real.exp t))
  ∀ (u : UnitTorus) (i : FreeSum.Cell n),
    ∀ᵐ z ∂Twin.law (ν₀) (OffBall.rawInfo W (closedBall (tile u i) (L/4))).le,
      ∀ p ∈ FreeSum.patch (1/(n:ℝ)) (M*Real.log A) 0,
        let q := View.baseAt u i p
        (∀ x ∈ ({q.1,q.2} : Set UnitTorus),
          ‖v.G z.1 (physicalHeatVector hτ x) - v.G z.2 (physicalHeatVector hτ x)‖ ≤ 1/A^220) ∧
        1 ≤ c ∧ 2*|K| * H ≤ c ∧ c ≤ Real.exp A ∧
          ∀ {l} (hl : l < s.grid.k), l < j → ∀ y, dist y q.2 ≤ 2*R →
            h.ProbeClose hl z.1 z.2 y H c

theorem twin_plate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B K : ℝ) (hp : m.Profiles) :
    ∃ H b : ℝ, 0 ≤ H ∧ 0 < b ∧ ∀ {κ : ℝ}, 0 < κ → κ ≤ b →
      ∀ᶠ M in atTop, ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
      A ≤ -w.1 → ∀ {j} (hj : j < s.grid.k) {t} (ht : t ∈ s.grid.arc j),
      -A ≤ t → t ≤ -β*A →
      ∀ {n : ℕ}, 1/(n:ℝ) ≤ Real.exp t → Real.exp t ≤ 2*(1/(n:ℝ)) →
      h.TwinPlate hj ht n M K H κ := by
  obtain ⟨D,H,γ,hD,hH,hγ,hpair⟩ := Room.close_probes W φ m B hp
  obtain ⟨D',C,γ',hD',hC₀,hγ',hcol⟩ := Room.matched_columns W φ m B hp
  refine ⟨H,γ/6,hH.le,by positivity,?_⟩
  intro κ hk hb
  filter_upwards [eventually_ge_atTop (221/γ')] with M hM
  have hm : 221 ≤ γ'*M := by rw [mul_comm];exact (div_le_iff₀ hγ').mp hM
  filter_upwards [hpair,hcol,eventually_ge_atTop C,eventually_ge_atTop (8/β),
    View.twin_cost (K:=K) (H:=H) M hk (by linarith only [hb] : 6*κ ≤ γ),
    View.twin_cost (K:=K) (H:=H) M (show 0 < κ/2 by positivity)
      (by linarith only [hb,hk] : 6*(κ/2) ≤ γ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop D),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop D'),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2*φ.radius + 2*m.d.φ.radius))]
    with A hA hB hC hu hcost hprice hl hl' hφ s w h hw j hj t ht ht₀ ht₁ n hn hn'
  let r := Real.exp t
  let a := 1/(n:ℝ)
  let R := 256*(1+|M|)*Real.log A*a/16
  have hr : 0 < r := Real.exp_pos _
  have ha : 0 < a := by linarith only [show r ≤ 2*a from hn',hr]
  have hlog := hD.trans hl
  have hlog' := zero_le_one.trans hlog
  have h₀ : 0 ≤ R := by unfold R; positivity
  have hR (d : ℝ) (hd : d ≤ Real.log A) (hd₀ : 0 ≤ d) : d*r ≤ R := by
    have hh := View.twin_width (M:=M) hd hlog' ha
    unfold R
    linarith only [hh,mul_le_mul_of_nonneg_left (show r ≤ 2*a from hn') hd₀]
  have htime := (s.grid.onArc hj.le ht).before
  change s.grid.t j ≤ RealAxis.HeatSymbol.time (-t) at htime
  rw [RealAxis.HeatSymbol.time,neg_neg] at htime
  have hs := (Real.sqrt_le_sqrt htime).trans_eq (Real.sqrt_sq hr.le)
  have he : Alarm.Thermal.Slender t := by
    have hu' := (div_le_iff₀' q.beta).mp hu
    refine ⟨Real.exp_le_one_iff.mpr (by linarith only [ht₁,hu']),?_⟩
    rw [← le_div_iff₀ (Real.exp_pos _),one_div, ← Real.exp_neg]
    linarith only [Real.pi_le_four,Real.add_one_le_exp (-t),ht₁,hu']
  have hl₀ : 256*(1+|M|)*Real.log A/(n:ℝ) = 256*(1+|M|)*Real.log A*a := by
    rw [show a = 1/(n:ℝ) from rfl,← mul_div_assoc,mul_one]
  have hz₀ (x : UnitTorus) : ∀ᵐ z ∂twins W (testing (4*R) x), matchOn j
      (m.restoredTape W φ h.data.i s.grid j z.1) (m.restoredTape W φ h.data.i s.grid j z.2)
      x (3*R) := by
    apply h.twin_region hj
    have h₁ := (h.spin_padding hw hj ht ht₀).trans (hR _ hφ
      (by have := φ.radius_nonneg; have := m.d.φ.radius_nonneg; positivity))
    linarith only [h₁]
  obtain ⟨_,_,h₃,_⟩ := hcost (le_refl A) ha
  obtain ⟨h₁,h₂,_,_⟩ := hprice (le_refl A) ha
  have hδ : 6*(κ/2/8)*(R/a) ≤ 6*(κ/8)*(R/r) := by
    rw [← mul_div_assoc,← mul_div_assoc _ R r,div_le_div_iff₀ ha hr]
    linarith only [mul_le_mul_of_nonneg_left (show r ≤ 2*a from hn') (mul_nonneg hk.le h₀)]
  have hδ' : 6*(κ/8)*(R/r) ≤ 6*(κ/8)*(R/a) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left h₀ ha hn) (by positivity)
  have hδ₁ := Real.exp_le_exp.mpr hδ
  have hδ₂ : Real.exp (6*(κ/8)*(R/r))^8 ≤ Real.exp (γ*(R/r)) := by
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right (show 6*κ ≤ γ by linarith only [hb])
      (div_nonneg h₀ hr.le)]
  unfold TwinPlate
  dsimp only
  intro u i
  have hs₀ : 256*(1+|M|)*Real.log A/(n:ℝ)/4 = 4*R := by rw [hl₀]; unfold R; ring
  have hu₀ := hz₀ (tile u i)
  rw [← hs₀] at hu₀
  filter_upwards [hu₀] with z hz p hpp
  rw [hl₀]
  have hpatch := @View.twin_patch n A M a hlog ha u i p hpp
  refine ⟨?_,h₁.trans hδ₁,h₂.trans hδ₁,(Real.exp_le_exp.mpr hδ').trans h₃,?_⟩
  · intro x hx
    have hu' := hpatch hx
    have hq : 0 ≤ 256*(1+|M|)*Real.log A*a := by positivity
    have hlocal := hz.shrink (y:=x) (ρ:=R) (by unfold R; linarith only [hu',h₀,hq])
    have hv := hB h hj ht he (hR _ hl' (zero_le_one.trans hD')) hlocal
      (show 0 < (h.contact hj.le ht).S/16 by linarith only [(h.contact hj.le ht).positive]) rfl
    refine hv.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ?_).trans
      (View.twin_power hγ' (show 1 ≤ A from by linarith only [s.pos,Real.log_le_sub_one_of_pos s.pos,hlog]) hC ha hm))
    · exact neg_le_neg (mul_le_mul_of_nonneg_left (by
        rw [div_le_div_iff₀ ha hr]
        unfold R
        linarith only [mul_le_mul_of_nonneg_left (show r ≤ 2*a from hn')
          (show 0 ≤ 256*(1+|M|)*Real.log A*a by positivity)]) hγ'.le)
    · exact hC₀.le
  · exact hA h hj.le hr hs (hR _ hl (zero_le_one.trans hD))
      (by have ha' := hpatch (x:=(View.baseAt u i p).2) (by simp); unfold R; linarith only [ha'])
      hδ₂ hz

end Room
end Gauge
end Critical.Shield.Method.Vary
