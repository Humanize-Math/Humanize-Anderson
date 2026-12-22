import Critical.AlarmFluxMixRead
import Critical.AlarmFluxMixRowFirst

/-! First-order jump estimates for the normalized marked column.
The factor from centering is explicit. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


local notation "μ" => supply P
local notation "τ" => Scan.Track.logRadius (full v)

theorem readRow_scale (p : UnitTorus) (F : Test) (s : ℝ) :
    readRow p (s • F) = s • readRow p F := by
  simp only [readRow,ContinuousMap.smul_apply,smul_eq_mul,Complex.ofReal_mul,
    integral_const_mul,← Complex.coe_smul]

theorem row_jump (ho : v.p.Origin W φ L B) (hj : j < v.j) (z : Space Ω)
    (p : UnitTorus) :
    let x := τ (j+1)
    readRow p (changeAt (full v) j z) = (radiusTime x)⁻¹ •
      (rawSlot x p (J (full v) (j+1) x z)-rawSlot x p (J (full v) j x z)) := by
  intro x
  rw [changeAt,readRow_sub,sample,sample,readRow_scale,readRow_scale,
    readRow_raw _ _ _ (J_real (full v) ho hj ((full v).outgoing hj) z),
    readRow_raw _ _ _ (J_real (full v) ho hj.le ((full v).incoming hj) z),smul_sub]

theorem eval_J_first (ho : v.p.Origin W φ L B) (hmv : MovingProbes m)
    (hj : j < v.j) (p : UnitTorus) :
    let x := τ (j+1)
    (radiusTime x)⁻¹ *
      (∫ z, ‖evaluation μ (J (full v) (j+1) x) x z p -
        evaluation μ (J (full v) j x) x z p‖ ∂μ) ≤
      2 * ∫ z, ‖readRow p (changeAt (full v) j z)‖ ∂μ := by
  intro x
  have he (k) (hk : k ≤ v.j) (hx : x ∈ Icc (τ k) (τ (k+1))) :
      Observable (J (full v) k x) ∧ (∫ z, evaluation μ (J (full v) k x) x z p ∂μ) = 0 := by
    obtain ⟨U,hm,hz,ht⟩ := form_tape (full v) ho hmv hk hx
    have hh := (sym_fields (full v) ho hk hx).2.observed
    exact ⟨hh,tape_center W φ v.p.i m v.p.r k hh U hm hz ht x p⟩
  obtain ⟨hu,hu'⟩ := he _ hj ((full v).outgoing hj)
  obtain ⟨hv,hv'⟩ := he _ hj.le ((full v).incoming hj)
  have hp := inv_nonneg.mpr (Mass.pos x).le
  refine (mul_le_mul_of_nonneg_left (centered_first hu hv x p hu' hv') hp).trans_eq ?_
  have he' (z : Space Ω) : ‖readRow p (changeAt (full v) j z)‖ =
      (radiusTime x)⁻¹ * ‖rawSlot x p (J (full v) (j+1) x z) - rawSlot x p (J (full v) j x z)‖ := by
    rw [row_jump ho hj,norm_smul,Real.norm_of_nonneg hp]
  simp_rw [he']
  rw [integral_const_mul,mul_left_comm]

theorem jump_mark_window (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (h : m.Profiles) (hmv : MovingProbes m)
    (L B : ℝ) :
    ∃ C d N : ℝ, 0 ≤ C ∧ 0 < d ∧
    ∀ {s : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) s},
      v.p.Origin W φ L B → N ≤ v.p.i.length → ∀ {j}, j < v.j →
      ∀ p : UnitTorus, let x := (full v).logRadius (j+1)
      (radiusTime x)⁻¹ *
        (∫ z, ‖evaluation (supply P) (J (full v) (j+1) x) x z p -
          evaluation (supply P) (J (full v) j x) x z p‖ ∂supply P) ≤
        C * Real.exp (-(d*v.p.i.length)) / (Real.exp x)^2 := by
  obtain ⟨D,hD,hr⟩ := first_row
  obtain ⟨H,b,N₁,hH,hb,hc⟩ := tape_changes (L := L) (B := B) W φ m h
  obtain ⟨A,d,hA,hd,hM⟩ := jump_first q
  obtain ⟨N₂,hm⟩ := eventually_atTop.1 hM
  obtain ⟨N₃,hfit⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  refine ⟨2*(D*A),d,max N₁ (max N₂ (2*N₃)),by positivity,hd,?_⟩
  intro s v ho hn j hj p x
  obtain ⟨hn₁,hn'⟩ := max_le_iff.mp hn
  obtain ⟨hn₂,hn₃⟩ := max_le_iff.mp hn'
  have hπ := (hfit v.p.N (by linarith only [hn₃,ho.high]) v.p.i ho.start.low).patch
    v.p.r (j+1) (hj.trans v.inside)
  let w := crossRadius v.p.r j
  have hw : 0 < w := Real.sqrt_pos.mpr (v.p.r.pos _)
  have hg (z : Space Ω) (p q : UnitTorus) : |changeAt (full v) j z (p,q)| ≤ H*w⁻¹^6 := by
    obtain ⟨F,_,hl,he⟩ := hc ho hn₁ (full v) j hj
    rw [he]
    exact (hl.decay _ _ _).trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb.le (div_nonneg dist_nonneg hw.le)))))
  have hv := hr hw (by positivity : 0 ≤ A*Real.exp (-(d*v.p.i.length)))
    (change_measurable (full v) ho hj) hg (hm _ hn₂ (full v) ho rfl hj hπ) p
  refine (eval_J_first ho hmv hj p).trans ((mul_le_mul_of_nonneg_left hv zero_le_two).trans_eq ?_)
  rw [show Real.exp x = w from Scan.jump_radius (full v) hj]
  ring

end Critical.Shield.Alarm.OffBall.Source.Mark

