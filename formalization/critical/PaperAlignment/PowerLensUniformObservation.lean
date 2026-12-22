import PaperAlignment.PowerLensUniformMotion
import PaperAlignment.EarlierTrialAll
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulObservationsiEarlierTrialAll3Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
open Alarm.OffBall Alarm.Selection Shot
variable {K₀ : ℝ}
variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
variable {F c ξ U₀ : ℝ} {d}
variable {V : Input} {γ η Z E K' : ℝ} {e}
variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}
set_option maxHeartbeats 1800000

theorem width_jump_observations (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (b₀ : ℝ) (hb₀' : 0 ≤ b₀) (hβ : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ {q : Plan β} (m : Method q.setup), historyExponent m = b₀ →
      ∀ {K u : ℝ}, SensorSetup W φ m B K u → RestartCover W φ m B K →
      Screens W φ m 2 B (crudePrice m+13) → Alarm.Family m → 103 < m.H → q.δ ≤ β →
      (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
      ∀ K₀ : ℝ, 0 ≤ K₀ → 6*(K₀+2) ≤ historyExponent m →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ (n : ℕ) (D₀ χ γ D V L : ℝ) (a c g : EarlierDrift),
        2 ≤ D₀ ∧ 0 < χ ∧ 0 < γ ∧ 0 < D ∧ 0 ≤ L ∧
        ∀ {θ : ℝ}, 0 < θ → ∃ κ η : ℝ, 0 < κ ∧ 0 < η ∧ η ≤ κ ∧
        ∀ K₂ Z : ℝ, 30 ≤ Z →
        let f := largePower θ (chosenPower Z) (2*n)
        ∃ g₀ : TrueRule q, ∀ M : ℝ, ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
          (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) → d.FilteredAtEnd →
          ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
          ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
          TrialBudget s (-A,x₀,0) (Tangent.Radii.radius N A θ 0) X H →
            let Z₀ := jumpAmount n V (focusedPolynomial a c A n f * d.paperMajor X H k)
              (d.paperMajor X H k)
            d.JumpRows e X k n f g₀ g H κ η K₀ K₂ Z₀ D L χ γ D₀ := by
  let H₀ := 256*(b₀+62)
  have hH₀ : 0 ≤ H₀ := by unfold H₀; positivity
  filter_upwards [trial_earlier_focused_conclusion W φ hβ hH₀,eventually_gt_atTop (0:ℝ)] with B hp hb
  intro q m hprice K u hs hcover hsc family hh hδ hgauge K₀ hK hK'
  have hm₀ : H₀ = 256*(historyExponent m+62) := by simp only [H₀,hprice]
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨a,c,G,L,C₀,C₁,_,_,_,_,hp⟩ := hp q m hs family hh hδ
  obtain ⟨D₂,D,γ,g,hD₂,hD,hγ,hinput⟩ := jump_inputs W φ m B family.profiles hβ
  filter_upwards [hp,jump_reserve_history family hh hb hδ hβ hT hcover,
    hs.width_supp_motions hsc hb family hT hh hδ hβ hgauge hK hK'] with R hp hb₀ hm
  filter_upwards [hp,hb₀,hm] with J hp hb₀ hm
  obtain ⟨n,D₁,χ,_,hχ,hp⟩ := hp
  let D₀ := max D₁ D₂
  have hD₀ : 2 ≤ D₀ := hD₂.trans (le_max_right _ _)
  let V := focusGrowth q.setup.M G L C₀ n
  let L' := ‖focusChange q.setup.M G L C₁ n‖
  refine ⟨n,D₀,χ,γ,D,V,L',a,c,g,hD₀,hχ,hγ,hD,norm_nonneg _,?_⟩
  intro θ hθ
  obtain ⟨κ,η,hκ,hη,hη',hm⟩ := hm hθ
  refine ⟨κ,η,hκ,hη,hη',?_⟩
  intro K₂ Z hZ f
  obtain ⟨g₀,hg₀⟩ := width_table W φ m B K₂ θ Z n hZ
  refine ⟨g₀,?_⟩
  intro M
  filter_upwards [hp θ M Z hZ,hb₀,hm M,hinput,hg₀ M,
    trial_jump_mist_physical W φ m hh B M θ Z n,trial_jump_global_moments W φ m B hh,
    trial_earlier_drift_physical W φ m family hh B M K₂ θ Z n g hZ,
    trial_earlier_panel_physical W φ m family hh B M K₂ θ Z n g₀ hZ,
    reserve_even (by decide : 0 < 128) W φ m B hh,eventually_ge_atTop (10:ℝ),eventually_ge_atTop D₀]
    with N hp hb₀ hm hinput hg₀ hmist hglobal hloc hsep hres hN hN'
  intro A C x₀ s d hr hx hrun hfilter k hk y hl hu hcut e X H hX Z₀
  obtain ⟨D₃,D₄,hD₃,hP₃,hD₄,hP₄,hp⟩ := hp d hr hx hrun
  have hw : A/2 ≤ - -A := (half_le_self s.pos.le).trans_eq (neg_neg A).symm
  have hv : ‖x₀.2.1‖ ≤ 1 := by
    have hg := nonneg_of_mul_nonneg_left (Real.pi_pos.le.trans hx.strength.1)
      (Real.sqrt_pos.mpr s.pos)
    have hsqrt : 8 ≤ Real.sqrt A := (Real.le_sqrt (by norm_num) s.pos.le).mpr
      (by norm_num; linarith only [s.large])
    rw [Real.norm_of_nonneg hg]
    have hh : x₀.2.1 * Real.sqrt A ≤ 8 :=
      hx.strength.2.trans (by linarith only [Real.pi_le_four])
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact hh.trans hsqrt) (Real.sqrt_pos.mpr s.pos)
  obtain ⟨_,⟨t⟩⟩ := hg₀ d hk hr (hres d hw hv) hl hu hcut X
  have hA := hN.trans d.fit.low
  obtain ⟨hplate,hpos,hsize⟩ := d.earlier_board_strength hx
  have hex := d.earlier_shot_horizon e hβ hk hl hu
  have hh₀ := hm.2 d hr hplate hpos hsize hrun e hex.1 hex.2.1
  have hwin : d.TrialNearWindow e k (f+2) κ η K₀ := d.trial_earlier_near_window e hr hk hl
    (by linarith only [hN]) hh₀
  have h₀' : 0 ≤ D₀ := by linarith only [hD₀]
  have h₁ : D₀ ≤ A^2 := (hN'.trans d.fit.low).trans
    (le_self_pow₀ (by linarith only [hA]) (by decide))
  have h₂ {U : ℝ} (hU : D₀*Real.exp y ≤ U) :=
    (mul_le_mul_of_nonneg_right (show D₂ ≤ D₀ from le_max_right _ _) (Real.exp_pos _).le).trans hU
  intro l hl' hl'' hl₀ p₀
  refine trial_jump_rows (e:=e) t hr hA hZ hl hu hwin hX
    (fun j => (candidate_range d.fit hr hk hA hl hu hcut j).1) hD₃ hD₄
    (hb₀ d hx hrun hfilter e (by rw [←hm₀];exact hP₃) hP₄) (fun {l} hl p => hglobal d hw hv X hX hl e p)
    h₀' h₁ hχ hγ hD.le ?_ (hsep d hk hr (neg_neg A) hx hl hu hcut X e t hX)
    ?_ (fun x {U} hU => hinput d hr hx hk y hl hu e t.slender x (h₂ hU)) hl' hl'' hl₀ p₀
  · intro p b U hU hU' hdist
    have hu₀ := (mul_nonneg h₀' (Real.exp_pos _).le).trans hU
    have hd := (mul_le_mul_of_nonneg_right
      (show D₁ ≤ D₀ from le_max_left _ _) (Real.exp_pos _).le).trans hU
    exact jump_collect t.slender hu₀ hU' (Real.exp_le_exp.mpr (neg_le_neg (min_le_right _ _)))
      (hmist d hk hr hx hl hu X e hX) (hp hk y hl hu hcut e X hX b hd hU' p p.2 (by simp) hdist)
  intro p U hU
  have hu₂ : Real.exp y ≤ U/2 := by
    linarith only [mul_le_mul_of_nonneg_right hD₀ (Real.exp_pos y).le,hU]
  exact hloc d hk hr hplate (neg_neg A) hx hl hu hcut X e t hX p hu₂
    (by linarith only [hu₂,Real.exp_pos y])

theorem width_jump_initial (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (b₀ : ℝ) (hb₀' : 0 ≤ b₀) (hβ : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ {q : Plan β} (m : Method q.setup), historyExponent m = b₀ →
      ∀ {K u : ℝ}, SensorSetup W φ m B K u → RestartCover W φ m B K →
      Screens W φ m 2 B (crudePrice m+13) → Alarm.Family m → 103 < m.H → q.δ ≤ β →
      (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
      ∀ K₀ : ℝ, 2 ≤ K₀ → 6*(K₀+2) ≤ historyExponent m →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → ∀ F : ℕ,
        ∃ (a : ℕ) (τ : ℝ), 0 < τ ∧
        ∀ M : ℝ, ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
          (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) → d.FilteredAtEnd →
          ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          Real.exp y ≤ (⌊A⌋₊:ℝ)^F * Tangent.Radii.radius N A θ 0 →
          ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
          TrialBudget s (-A,x₀,0) (Tangent.Radii.radius N A θ 0) X H →
            d.JumpPaper e X k a H K₀ τ ∧ d.JumpRare e X k (a+1) H := by
  let H₀ := 256*(b₀+62)
  have hH₀ : 0 ≤ H₀ := by unfold H₀; positivity
  filter_upwards [earlier_physical_probes W φ hβ hH₀,eventually_gt_atTop (0:ℝ)] with B hp hb
  intro q m hprice K u hs hcover hsc family hh hδ hgauge K₀ hK hK'
  have hm₀ : H₀ = 256*(historyExponent m+62) := by simp only [H₀,hprice]
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨L₀,c,D₀,G,L,α,_,hD₀,_,_,_,hp⟩ := hp q m hs hsc family hT hh hδ hgauge
  filter_upwards [hp K₀ (by linarith only [hK]) hK',
    hs.width_supp_motions hsc hb family hT hh hδ hβ hgauge (by linarith only [hK]) hK',
    width_jump_far_rows family hh hb hδ hβ hcover hK',
    jump_reserve_history family hh hb hδ hβ hT hcover] with R hp hm hf hb₀
  filter_upwards [hp,hm,hf,hb₀] with J hp hm hf hb₀
  obtain ⟨a₀,n,r,_,l,D₁,J₁,F₁,δ,hD₁,_,_,hδ',hp⟩ := hp
  obtain ⟨δ₀,γ₀,hδ₀,hγ₀,hf⟩ := hf
  obtain ⟨r',hstart⟩ := trial_earlier_start_prepared W φ m hb family.profiles a₀
  intro θ hθ F
  let Z := (F:ℝ)+30
  have hZ : 30 ≤ Z := by unfold Z; linarith only [Nat.cast_nonneg (α:=ℝ) F]
  let f := largePower θ (chosenPower Z) (2*n)
  have hF : F ≤ f+2 := by
    have hu : (F:ℝ) < (f:ℝ) := lt_of_le_of_lt (by unfold Z;linarith : (F:ℝ) ≤ Z)
      (large_exponent _ _ _)
    have hF' : F < f := by exact_mod_cast hu
    omega
  obtain ⟨κ,η,_,hη,_,hm⟩ := hm hθ
  obtain ⟨E,hE,hf⟩ := hf
  obtain ⟨ρ,τ,hρ,hρ₁,hρ₂,hρ₃,hρ₄,hτ,hτ₁,hτ₂,hτ₃⟩ :=
    jump_base_pace a₀ n hη hδ' hE hδ₀ hγ₀
  obtain ⟨a,hpoly⟩ := jump_base_poly φ m a₀ θ κ η τ D₁ J₁ F₁ f r' l
  have h₀' : 1 ≤ earlierDilation n*240 := by
    unfold earlierDilation
    linarith only [show (1:ℝ) ≤ 1200^(2*n) from one_le_pow₀ (by norm_num)]
  refine ⟨a,τ,hτ,?_⟩
  intro M
  obtain ⟨_,_,_,_,_,hp⟩ := hp hθ M
  obtain ⟨_,hp⟩ := hp K₀ Z hZ
  filter_upwards [hp 128 (by decide),hm M,hstart 128 (by decide),hf M,hb₀,hpoly,trial_jump_global_moments W φ m B hh,
    eventually_ge_atTop (64:ℝ),eventually_ge_atTop E,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))] with N hp hm hstart hf hb₀ hpoly hg hN he hlog
  intro A C x₀ s d hr hx hrun hfilter k hk y hl hu hcut e X H hX
  have ha := hN.trans d.fit.low
  have hA : 1 ≤ A := by linarith only [ha]
  have hH := hX.nn
  have hQ := d.floor_le_paperMajor hk.le X hH hlog
  have hA₀ : 1 ≤ (⌊A⌋₊:ℝ) := by
    linarith only [ha,Nat.lt_floor_add_one A]
  have hcut' := hcut.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hA₀ hF) (d.fit.pos (Nat.zero_le _)).le)
  obtain ⟨D,E₀,Y,F',hm₁,hp₁,hm₂,hp₂,_,hw⟩ := hp.2 d hr hx hrun
  obtain ⟨e',hread⟩ := hw hk y hl hu
  obtain ⟨hb₁,_,hc₁⟩ := hread.2.2.1 hcut'
  obtain ⟨hplate,hpos,hsize⟩ := d.earlier_board_strength hx
  have hex := d.earlier_shot_horizon e hβ hk hl hu
  have hwin : d.TrialNearWindow e k (f+2) κ η K₀ := d.trial_earlier_near_window e hr hk hl
    (by linarith only [hN]) (hm.2 d hr hplate hpos hsize hrun e hex.1 hex.2.1)
  have hb' := d.trial_earlier_start_rows e a₀ hk hl hcut' hwin r'
    (hstart d (neg_neg A) hx (f+2) hk y e hl hu hcut')
  have hw₀ : A/2 ≤ - -A := (half_le_self s.pos.le).trans_eq (neg_neg A).symm
  have hv : ‖x₀.2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hpos]
    nlinarith only [hsize,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x₀.2.1)]
  let i := (f+2)*2+4
  let S := earlierFirstTariff q A J₁ F₁ i (i*l)
  have hc : ∀ {U : ℝ}, D₁*Real.exp y ≤ U → U ≤ A^3*Real.exp y →
      d.TrialEarlierFirstRows e D E₀ a₀ k (f+2) r' κ η K₀ U (U/earlierDilation n) δ S := by
    intro U hU hU'
    have hU₀ := (mul_nonneg (by linarith only [hD₁,hD₀] : 0 ≤ D₁) (Real.exp_pos _).le).trans hU
    exact trial_earlier_first_rows (fun b => hc₁ b hU hU') hb₁ hb' hwin hcut'
      (by unfold earlierDilation; positivity)
  let T := jumpBaseFactor φ m a₀ N θ A κ η S f r'
  have hh₀ : d.JumpInner e X k H E D₁ ρ T (earlierDilation n*240) := by
    intro l hj hl₀
    exact trial_jump_base_rows (d:=d) (e:=e) (κ:=κ) (η:=η) (a₀:=a₀) (g₁:=r') (f:=f) (S:=S) (n:=n) hk hX hl hcut' hQ
      hK hρ hρ₁ hρ₂ hρ₃ hρ₄ (he.trans d.fit.low) hA hb' hc hm₂ hm₁
      (hb₀ d hx hrun hfilter e (by rw [←hm₀];exact hp₂) hp₁)
      (fun {l} hl p => hg d hw₀ hv X hX hl e p) hj hl₀
  have hh₁ : d.JumpRange e X k H K₀ τ (2*T*Real.exp (τ*D₁)) := by
    intro l hj hj'
    exact jump_window_join (e:=e) hk.le hH (show 2 ≤ T from le_max_left _ _) h₀'
      (by linarith only [hD₀,hD₁] : 2 ≤ D₁) hτ hτ₁ hτ₂ hτ₃ hh₀
      (hf d hr hx hrun hk y hl hu e X hX) hj hj'
  have h₁ : 2*T*Real.exp (τ*D₁) ≤ A^a :=
    ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm).trans (hpoly A d.fit.low)
  have h₂ : d.JumpRange e X k H K₀ τ (A^a) := by
    intro l hj hj'
    exact jump_range_grow (e:=e) ((mul_nonneg (Real.exp_pos _).le hH).trans hQ) hh₁ h₁ hj hj'
  exact ⟨jump_range_geometry (e:=e) hk.le hr hl hp.1 h₂,
    jump_range_rare (e:=e) (by linarith only [ha]) hK hH hQ h₂⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end

