import PaperAlignment.EarlierUniOrder

/-! Arbitrary positive integer moment order and exponential price, using the available history margin in the calibrated small coupling regime. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniBudgetUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

local notation "EP" => Op × Input × (ℕ → Op)
local notation "CRow" => C(UnitTorus,ℝ)
local notation "obs" => s.grid.firstFace y
local notation "n₀" => (⌊A⌋₊:ℝ)
variable {v : ℕ → Ω} {X : TangentV} {O : EP}
variable {σ : ℝ} {a : EarlierDrift} {x : UnitTorus} {p : PT}
open SignedKernel
theorem uni_warm_errors {ρ : ℕ} (hρ : ρ ≠ 0) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B M K₂ θ Z : ℝ) (hK : 2*K₂ ≤ historyExponent m)
    (n : ℕ) (hZ : 30 ≤ Z) (a : EarlierDrift) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∀ᶠ N in atTop, ∀ {A C y : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k : ℕ} (hk : k < Tangent.Radii.count N A θ),
      Regime C N θ → d.ThermalReserve (2*ρ) → -w.1 = A →
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      (⌊A⌋₊:ℝ)^(largePower θ (chosenPower Z) (2*n)+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
      ∀ (X : TangentV) {H : ℝ}, TrialBudget s w (Tangent.Radii.radius N A θ 0) X (A^6*H) →
      ∀ (e : s.Shot y), Alarm.Thermal.Slender y →
      ∃ Y : (ℕ → Ω) → ℝ, Bound ν₀ ρ Y (Real.exp (-K₂*A)*H) ∧ ∀ᵐ z ∂ν₀,
        z ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
        ∀ j : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k j
        let hi : i ≤ Tangent.Radii.count N A θ := (candidate_le _).trans hk.le
        d.BriefWarmReserve hi X y a δ₀ (Room.focusedExponent m) z (Y z) := by
  let ξ₀ := Room.focusedExponent m
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((Room.RawMotion.window_response W φ m B).and (focus_tail_rates q ξ₀ hδ₀))
  filter_upwards [brief_dual_order (by omega : 2*ρ ≠ 0) W φ m B M (K₂+2) θ Z n hZ a,
    eventually_ge_atTop T,eventually_ge_atTop (4*φ.radius),
    eventually_ge_atTop (10:ℝ),eventually_ge_atTop (4*q.setup.loss.K),
    eventually_ge_atTop (8*((2+1)+B+1)+2),eventually_ge_atTop (((2*(2*n)+1:ℕ):ℝ)+1)]
      with N hf h₄ h₅ h₆ h₇ h₈ h₉ A C y s w d k hk hr hres hw hl hu hs X H hX e t
  have hw' : A/2 ≤ -w.1 := (half_le_self s.pos.le).trans_eq hw.symm
  have he' : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
    let r := d.room.self_of_nhds
    have hu' : r.data.i.ε = Real.exp (-(-w.1)) := record_scale r.pos w.2.1
    rw [hu',Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [d.fit.low,h₅,hw',Real.add_one_le_exp (-w.1)]
  have hξ : historyExponent m + (K₂+1+6) + 80 ≤ ξ₀ := by
    unfold ξ₀ Room.focusedExponent
    linarith only [hK]
  have ht : Real.exp (-(6*A)) ≤ s.startTime := by
    rw [←neg_mul]
    exact micro_bottom (by norm_num) (s.start 0).hb (h₈.trans d.fit.low)
      (by rw [record_length]; linarith only [s.pos])
  obtain ⟨ht₁,ht₂⟩ := hT A (h₄.trans d.fit.low)
  obtain ⟨V,hV,hv⟩ := hf d hk hr hres hl hu hs X hX e t
  let I := Fin (2*(2*n)+1)
  let i (j : I) := candidate θ (chosenPower Z) k j
  have hi (j : I) : i j ≤ Tangent.Radii.count N A θ :=
    (candidate_le (p := chosenPower Z) (θ := θ) (k := k) j.val).trans hk.le
  let σ := scaling w A (Tangent.Radii.radius N A θ 0) X
  have hσ : 0 < σ := Shot.factor_pos A (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X
  have hH := nonneg_of_mul_nonneg_right hX.nn (pow_pos s.pos 6)
  have hh (j : I) : ∃ U : (ℕ → Ω) → ℝ, Bound ν₀ ρ U (Real.exp (-(K₂+1)*A)*H) ∧
      ∀ᵐ z ∂ν₀, 0 ≤ U z ∧ (z ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
        ∀ l ∈ Finset.Ico (level s N θ (i j)) (s.grid.firstFace y),
        d.focusTail (hi j) X z δ₀ ξ₀ l ≤ U z/σ) := by
    have ho := ht₁ d.room.self_of_nhds d.room he' (d.motion (hi j) X)
    by_cases hne : forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0
    · refine ⟨_,(Bound.zero (H:=ℝ)).mono (by positivity),?_⟩
      filter_upwards [d.earlier_focus_idle_guard (hi j) X e hr ho hne] with z hz
      exact ⟨le_rfl,fun hm l hl => by simpa using (hz hm).2 δ₀ ξ₀ l hl⟩
    obtain ⟨U,hU,hu⟩ := d.uni_order_tail_window hρ (hi j) X e hr ho hres hX
      (hX.scale hne) hξ (h₆.trans d.fit.low) (h₇.trans d.fit.low) (ht₂ ht)
    refine ⟨U,hU.mono ?_,hu⟩
    have he := strip_scale (K₂:=K₂+1) s.pos hX.nn
    rw [Real.norm_of_nonneg hX.nn,mul_comm (A^6*H)] at he
    exact he
  choose U hU hU' using hh
  let Y := fun z => ∑ j : I, ‖U j z‖
  have hY := Bound.uniform_sum (T:=fun j z => ‖U j z‖) hρ
    Finset.univ (fun j _ => (hU j).norm)
  rw [Finset.card_univ,show Fintype.card I = 2*(2*n)+1 from Fintype.card_fin _] at hY
  have h₂ := ((hV.limit (by omega : ρ ≤ 2*ρ)).norm.scale (Real.exp A)).add hY hρ
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,←mul_assoc (Real.exp A),←Real.exp_add,
    show A + -(K₂+2)*A = -(K₂+1)*A by ring] at h₂
  refine ⟨_,h₂.mono ?_,?_⟩
  · rw [show Real.exp (-(K₂+1)*A)*H+((2*(2*n)+1:ℕ):ℝ)*(Real.exp (-(K₂+1)*A)*H) =
      (1+((2*(2*n)+1:ℕ):ℝ))*(Real.exp (-(K₂+1)*A)*H) by ring]
    refine (mul_le_mul_of_nonneg_right (show 1+((2*(2*n)+1:ℕ):ℝ) ≤ Real.exp A by
      linarith only [h₉,d.fit.low,Real.add_one_le_exp A]) (by positivity)).trans_eq ?_
    rw [←mul_assoc (Real.exp A),←Real.exp_add,show A + -(K₂+1)*A = -K₂*A by ring]
  filter_upwards [hv,ae_all_iff.mpr hU'] with z hz hU₀ hsafe j jj hj
  have hY₀ : 0 ≤ Y z := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hV₀ : 0 ≤ Real.exp A*‖V z‖ := by positivity
  have hj' := hz j
  dsimp only at hj'
  rw [d.point_time] at hj'
  refine ⟨add_nonneg hV₀ hY₀,(mul_le_mul_of_nonneg_left (hj'.trans (le_abs_self _))
    (Real.exp_pos _).le).trans (le_add_of_nonneg_right hY₀),?_⟩
  intro l hl
  have h₃ : U j z ≤ Y z := (le_abs_self _).trans
    (Finset.single_le_sum (f:=fun i => ‖U i z‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j))
  exact ((hU₀ j).2 hsafe l hl).trans (div_le_div_of_nonneg_right
    (h₃.trans (le_add_of_nonneg_left hV₀)) hσ.le)



variable {τ : ℝ} (hτ : 0 < τ) (huτ : τ ≤ 1/100)
theorem uni_warm_terminal {ρ : ℕ} (hρ : ρ ≠ 0) (K₂ : ℝ) (d : Board s w N θ M) (hi : i ≤ endIndex) (X : TangentV)
    (e : s.Shot y) (hr : Regime C N θ)
    (ho : Room.WindowResponse d.room.self_of_nhds (d.motion hi X).response (d.motion hi X).off)
    (hl : (ind i) ≤ s.grid.firstFace y)
    (h : d.ThermalReserve (2*ρ)) {H₁ : ℝ} (hv : TrialBudget s w (r₀) X H₁)
    (hA : 10 ≤ A) (hn : 4*q.setup.loss.K ≤ A)
    (hδ : 20*(historyExponent m+(K₂+1+6)+80)/lensDecay q hτ huτ ≤ A) :
    ∃ U : (ℕ → Ω) → ℝ, Bound ν₀ ρ U (Real.exp (-(K₂+1+6)*A)*H₁) ∧
      ∀ᵐ z ∂ν₀, z ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) → d.mildMist hτ huτ y hi X z ≤ U z := by
  have hH := hv.nn
  by_cases hv' : forward (r₀) w.2.1.2.1 X = 0
  · exact ⟨_,(Bound.zero (H:=ℝ)).mono (by positivity),d.mild_mist_idle hτ huτ hi X e hr ho hl hv'⟩
  let ξ := historyExponent m+(K₂+1+6)+80
  let t := 2*Real.exp (-(lensDecay q hτ huτ/2*(A^2/10)))
  have ht' : 0 ≤ t := by unfold t; positivity
  have hξ : historyExponent m + (K₂+1+6) + 80 ≤ ξ := by unfold ξ;linarith only []
  have ht : t ≤ 3*Real.exp ((13-ξ)*A) := by
    have hδ₀ : 0 < lensDecay q hτ huτ := (Room.lens_compact_pulse q hτ huτ).choose_spec.choose_spec.2.1
    refine mul_le_mul (by norm_num : (2:ℝ) ≤ 3) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (by norm_num)
    unfold ξ
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ₀).mp hδ) s.pos.le,s.pos]
  have hs := hv.scale hv'
  obtain ⟨U,hU,hu⟩ := d.uni_order_envelope hρ hi X h hv hs
  have hn' : (s.grid.k:ℝ)+1 ≤ Real.exp A := by
    refine (add_le_add s.grid.count le_rfl).trans ?_
    have he := Real.add_one_le_exp (A/2)
    rw [show A = A/2+A/2 by ring,Real.exp_add]
    refine le_trans ?_ (mul_self_le_mul_self (by linarith only [hA]) he)
    linarith only [mul_le_mul_of_nonneg_right hn s.pos.le,s.pos]
  have hB := ((Bound.constant (μ:=ν₀) (p:=ρ) (x:=H₁) (Real.norm_of_nonneg hH).le).add
    hU hρ).scale t
  rw [Real.norm_of_nonneg ht'] at hB
  refine ⟨_,hB.mono (earlier_focus_tail_pay hA hn' (historyExponent_nonneg m) hH hξ ht' ht),?_⟩
  have hm := d.room.self_of_nhds.safe_meas e.bound
  filter_upwards [hu,(ae_restrict_iff' hm).mp (d.point_follows e hi hr ho)] with z hz hf
  obtain ⟨hU₀,hj⟩ := hz
  intro hz
  have hw (l) (hl : l ≤ s.grid.firstFace y) : z ∈ d.room.self_of_nhds.safe l := by
    intro hh
    rcases hh with hh | hh
    · exact hz (Or.inl hh)
    obtain ⟨j,hj,hv⟩ := mem_iUnion₂.mp hh
    exact hz (Or.inr (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le hl),hv⟩))
  have hs₀ (l) (hl : l ≤ s.grid.firstFace y) :=
    (hj l (hl.trans e.bound) (hw l hl)).trans (le_add_of_nonneg_left hH)
  exact mild_operator_estimate hτ huτ (e:=e) hl (hf hz) hs₀

theorem uni_warm_mist {ρ : ℕ} (hρ : ρ ≠ 0) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B M K₂ θ Z : ℝ)
    (n : ℕ) :
    ∀ᶠ N in atTop, ∀ {A C y : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k : ℕ} (hk : k < Tangent.Radii.count N A θ),
      Regime C N θ → d.ThermalReserve (2*ρ) → -w.1 = A →
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      ∀ (X : TangentV) {H : ℝ}, TrialBudget s w (Tangent.Radii.radius N A θ 0) X (A^6*H) →
      ∀ (e : s.Shot y), 
      ∃ Y : (ℕ → Ω) → ℝ, Bound ν₀ ρ Y (Real.exp (-K₂*A)*H) ∧ ∀ᵐ z ∂ν₀,
        z ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
        ∀ j : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k j
        let hi : i ≤ Tangent.Radii.count N A θ := (candidate_le _).trans hk.le
        d.mildMist hτ huτ y hi X z ≤ Y z := by
  obtain ⟨T,hT⟩ := eventually_atTop.1
    (Room.RawMotion.window_response W φ m B)
  filter_upwards [eventually_ge_atTop (20*(historyExponent m+(K₂+1+6)+80)/lensDecay q hτ huτ),
    eventually_ge_atTop T,eventually_ge_atTop (4*φ.radius),
    eventually_ge_atTop (10:ℝ),eventually_ge_atTop (4*q.setup.loss.K),
    eventually_ge_atTop ((2*(2*n)+1:ℕ):ℝ)]
      with N hf h₄ h₅ h₆ h₇ h₈ A C y s w d k hk hr hres hw hl hu X H hX e
  have hw' : A/2 ≤ -w.1 := (half_le_self s.pos.le).trans_eq hw.symm
  have he' : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
    let r := d.room.self_of_nhds
    have hu' : r.data.i.ε = Real.exp (-(-w.1)) := record_scale r.pos w.2.1
    rw [hu',Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [d.fit.low,h₅,hw',Real.add_one_le_exp (-w.1)]
  let I := Fin (2*(2*n)+1)
  let i (j : I) := candidate θ (chosenPower Z) k j
  have hi (j : I) : i j ≤ Tangent.Radii.count N A θ :=
    (candidate_le (p := chosenPower Z) (θ := θ) (k := k) j.val).trans hk.le
  have hH := nonneg_of_mul_nonneg_right hX.nn (pow_pos s.pos 6)
  have hh (j : I) := d.uni_warm_terminal hτ huτ hρ K₂ (hi j) X e hr
    (hT A (h₄.trans d.fit.low) d.room.self_of_nhds d.room he' (d.motion (hi j) X))
    ((d.level_le hk.le (candidate_le _) hr).trans (d.shot_between hk hl hu).2.1)
    hres hX (h₆.trans d.fit.low) (h₇.trans d.fit.low) (hf.trans d.fit.low)
  choose Y hY hY' using hh
  have he := strip_scale (K₂:=K₂+1) s.pos hX.nn
  rw [Real.norm_of_nonneg hX.nn,mul_comm (A^6*H)] at he
  have hy := Bound.uniform_sum (T:=fun j z => ‖Y j z‖) hρ
    Finset.univ (fun j _ => ((hY j).mono he).norm)
  rw [Finset.card_univ,show Fintype.card I = 2*(2*n)+1 from Fintype.card_fin _] at hy
  refine ⟨_,hy.mono ?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right (show ((2*(2*n)+1:ℕ):ℝ) ≤ Real.exp A by
      linarith only [h₈,d.fit.low,Real.add_one_le_exp A]) (by positivity)).trans_eq ?_
    rw [←mul_assoc (Real.exp A),←Real.exp_add,show A + -(K₂+1)*A = -K₂*A by ring]
  filter_upwards [ae_all_iff.mpr hY'] with z hz hs j
  exact (hz j hs).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f:=fun i => ‖Y i z‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)))



end Board
end Gauge
end Critical.Shield.Method.Vary
end