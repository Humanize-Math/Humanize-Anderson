import PaperAlignment.PowerLensSlideData

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulSlidingSupplyLaw : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 13800000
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

open Alarm.OffBall Alarm.Selection

theorem sliding_inputs_physical (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier)
    {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) (K₀ : ℝ) (hK : 2 ≤ K₀) :
    letI : HeatRatio := ⟨σ,hσ,uσ.trans (by norm_num)⟩
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      q.setup.g = β ∧ ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/5000 →
      ∃ (a : ℕ) (τ : ℝ), 0 < τ ∧ ∀ᶠ M in atTop, ∀ v o : ℕ,
        ∀ᶠ A in atTop, ∃ s : Gauge W φ m B A,
          ∀ {x₀ : State}, Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) →
          let N := (⌊A⌋₊:ℝ)
          ∃ d : Board s (-A,x₀,0) N θ M,
          d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) ∧
          ∀ {k : ℕ}, k < Tangent.Radii.count N A θ →
          ∀ {a₁ b₁ : ℝ}, |a₁| ≤ A → |b₁| ≤ A → ∀ x : TangentV,
            let X := Tangent.Match.trial a₁ b₁ x₀.2.1 x
            let H := trialInput x₀.2.1 (⌊A⌋₊:ℝ) x
            d.SlidingInputs hσ uσ X k a v o H K₀ τ := by
  letI : HeatRatio := ⟨σ,hσ,uσ.trans (by norm_num)⟩
  have hT := FixedMass.talenti_sharp_sobolev_four
  have hK' : 0 < K₀+6+2 := by linarith only [hK]
  have hlow : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ 1/(K₀+6+2) :=
    nhdsWithin_le_nhds (ge_mem_nhds (by positivity : 0 < 1/(K₀+6+2)))
  filter_upwards [sliding_T_supp_early_rows hσ uσ W φ,sliding_T_supp_joint_motions hσ uσ W φ,hlow] with β hβ₁ hβ₂ hb₀
  obtain ⟨p,c,hc,hpr⟩ := hβ₁
  obtain ⟨p₂,c₂,hc₂,hpr₂⟩ := hβ₂
  have hH : 0 ≤ 256*(historyExponent (p.base φ)+66) := by
    linarith only [historyExponent_nonneg (p.base φ)]
  filter_upwards [Gauge.exists_large (β:=β) W φ,p.sensorSetup φ W,brief_warm_physical W φ p.tiny hH,
    p.restart_cover φ W hT,sliding_moving_gate_ready W φ p.positive p.tiny (256*(((p.jumpCost φ+100)+14)+4)),
    sliding_opening_ready W φ p.positive p.tiny hσ uσ,
    mild_jump_every_window hσ uσ W φ (historyExponent (p.base φ)) (historyExponent_nonneg _) p.tiny,
    eventually_gt_atTop (0:ℝ),hpr,hpr₂] with B hg hs hp hcov hgate hopen happ hb hpr hpr₂
  obtain ⟨l⟩ := Alarm.Direct.exists_list
  obtain ⟨i,⟨hc,_⟩,⟨_,γ,hγ,hearly⟩,⟨_,γ₂,hγ₂,hdist⟩,hcov⟩ :=
    ((Trajectory.Chart.calibrated_heat φ W p hT le_rfl hb l).and
      ((hpr l).and ((hpr₂ l).and (hcov l)))).exists
  let q := p.heatSeed φ W B
  let m := p.heatCandidate φ W B l i
  have hh : 103 < m.H := by unfold m; rw [hc.score]; norm_num
  have hδ : q.δ ≤ β := hc.gap.le
  obtain ⟨family⟩ := hc.family
  have hM := hg q m hc.step
  let K := p.weightBound φ
  have hs := hs l i
  have hK₁ : 2 ≤ K₀+6 := by linarith only [hK]
  have happ := happ m (p.candidate_history φ W B l i) hs hcov hc.screens family hh hδ hM (K₀+6) hK₁
    (jump_history_fit m hK₁ hδ hb₀)
  obtain ⟨a,G,L,C₀,hG,hL,hC,hp⟩ := hp q m hs family hh hδ
  refine ⟨q,m,rfl,?_⟩
  have hregis := hs.moving_register hcov hc.screens hb family hT hh hδ p.tiny hM
  have htend : Tendsto (fun r : ℝ => 2*r) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  let L' := frozenExponent q m.H K+100
  have hc' : L' = p.jumpCost φ + 100 := congrArg (· + 100) (p.candidate_cost φ W B l i)
  have hcL : 0 ≤ L'+14 := by
    unfold L'
    linarith only [frozenExponent_history m K,historyExponent_nonneg m]
  have hguard := terminal_safe (restartPrice_nonneg m K) family hh hb hδ p.tiny hT hcov.1 hcov.2
  have hopen := hopen m hs hcov hc.screens family hh hδ hM
  filter_upwards [hp,hearly,hdist,hregis,htend.eventually (hgate m family hh hδ),htend.eventually hguard,hopen,happ]
    with R hp hearly hdist hregis hgate hguard hopen happ
  filter_upwards [hp,eventually_gt_atTop (0:ℝ),hearly,hdist,hregis,htend.eventually hgate,htend.eventually hguard,hopen,happ]
    with J hp hJ hearly hdist hregis hgate hguard hopen happ
  obtain ⟨n,he⟩ := hp
  intro θ hθ hθ'
  obtain ⟨a₀,τ,hτ,happ⟩ := happ hθ
  refine ⟨a₀+6,τ,hτ,?_⟩
  filter_upwards [hregis hθ hθ',eventually_gt_atTop (0:ℝ)] with M hregis hM'
  obtain ⟨r,o₀,hr,hregis⟩ := hregis
  let Z : ℝ := 30
  have hZ : 30 ≤ Z := le_rfl
  let f := largePower θ (chosenPower Z) (2*n)
  let t := max (f+2) (2*(o₀+32))
  obtain ⟨g₀⟩ := brief_full_rule q hσ uσ
  let g := g₀.single
  have hG' : 0 ≤ focusGrowth q.setup.M G L C₀ n := by
    have := q.setup.nonneg
    have := zero_le_one.trans hG
    have := zero_le_one.trans hL
    unfold focusGrowth focusMultiplier focusFactor
    positivity
  obtain ⟨C,hC,hprice⟩ := contact_price_paid hσ uσ g a n hG'
  intro v' o'
  let v₀ := v'+1
  let o := max o' 12
  let v := v₀+1
  obtain ⟨P₀,hP₀⟩ := eventually_atTop.1 ((happ M).and (charged_moment W φ m B hh))
  obtain ⟨κ,hκ,hdist⟩ := hdist f (v+1) o hθ
  obtain ⟨T,hT'⟩ := eventually_atTop.1 ((hdist M).and ((brief_point_changes hσ W φ m B).and
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 100 (2/θ))))))
  have hβ : β ≤ 1/100000000 := p.tiny
  have ht₁ : θ ≤ 1 := hθ'.trans (by norm_num)
  have hprice₀ := brief_local_costs (by decide : (256:ℕ) ≠ 0) W φ m B M 3 θ Z n g.hκ
    ((stripPulse g.hκ*g.L)^2) (sq_nonneg _) (f*2*7+6) σ
  have hprice₁ := brief_local_costs (by decide : (256:ℕ) ≠ 0) W φ m B M 3 θ Z n a.hκ
    (stripWarmFactor a.hκ a.L (Real.exp (2*a.κ))) (strip_warm_factor_nn _ _ (Real.exp_pos _).le) (f*2*9+42) σ
  have hres := reserve_even (by decide : 0 < 128) W φ m B hh
  obtain ⟨N₀,h₀'⟩ := eventually_atTop.1 (((hearly f (v+(f*2*9+42)) o |M|).and (he θ M Z hZ hσ uσ g)).and ((Tangent.Radii.fits hθ ht₁).and
    ((Tangent.Radii.prepared hθ hM').and ((Tangent.Radii.regime (le_refl 0) hθ hθ').and
      (hres.and (hprice₀.and hprice₁))))))
  let a' := overhead θ (r+20) + (r+13)
  obtain ⟨V,hV⟩ := eventually_atTop.1
    ((hregis (r+20) (v+o) (by omega) (by omega)).and
     (mild_zero_motion hσ (uσ.trans (by norm_num)) W φ m B hh))
  obtain ⟨V',hV'⟩ := eventually_atTop.1 (crude_exact_rows hσ uσ W φ m B hh)
  filter_upwards [hM,Gauge.rooms_of_safe W φ m B (2*J) hM (by positivity),
    eventually_ge_atTop (N₀+1),eventually_ge_atTop (10:ℝ),eventually_ge_atTop (T+1),
    eventually_ge_atTop (810:ℝ),hprice v,eventually_ge_atTop (V+1),
    eventually_ge_atTop (2*φ.radius),eventually_ge_atTop m.d.φ.radius,
    immediate_rate a' (v+o) hcL,hgate (immediate_order a' (v+o)),
    hopen θ M t v o,eventually_ge_atTop (C+1+1+1),
    eventually_ge_atTop (P₀+1),eventually_ge_atTop (480*((↑(a₀+6:ℕ):ℝ)+1)/τ),
    Gauge.account W φ m B,brief_price_eventually hσ uσ q (historyExponent m+52),
    (green_rate_zero (v'+1)).eventually (ge_mem_nhds zero_lt_one),
    hguard,eventually_ge_atTop (V'+1),Cloud.eventual_half (by norm_num : (0:ℝ) < 2) (v:ℝ)]
      with A hg hr₀' h₁ h₂ ht hA hprice hV₀ hφ hμ hrate hgate hopen hC₀ hP₀' hsep hacc hfee hgreen hguard hV₁ hsmall
  obtain ⟨s⟩ := hg
  refine ⟨s,?_⟩
  intro x₀ hx hrun N
  have hn : N₀ ≤ N := by unfold N;linarith only [h₁,Nat.lt_floor_add_one A]
  have hw : ∀ᶠ u in 𝓝 (-A,x₀,(0:State)), s.Room u := hr₀' s
    (by change A ≤ - -A;rw [neg_neg]) (by change - -A ≤ (⌊A⌋₊:ℝ)+1;rw [neg_neg];exact (Nat.lt_floor_add_one A).le)
    (by change Trajectory.Body.Safe β (2*J) (- -A) x₀; rwa [neg_neg])
  obtain ⟨⟨hearly,he⟩,hf,hgrid,hreg,hres,hprice₀,hprice₁⟩ := h₀' N hn
  have fit := hf (Nat.floor_le (by linarith only [h₂] : 0 ≤ A))
    (by linarith only [h₂,Nat.lt_floor_add_one A])
  have hm : MeasurableSet (Set.univ : Set (ℕ → Ω)) := MeasurableSet.univ
  let d := Board.create fit hβ hw (hgrid fit) hm
  have hdg := create_good_of_monotone fit hβ hw (hgrid fit) hm
    (fun _ hi => d.level_le le_rfl hi hreg)
  have hs := hdg.trans (Set.inter_univ _)
  obtain ⟨D,D',hD₀,hP,hD',hP',he⟩ := he d hreg hx hrun hs.subset
  have hw' : A/2 ≤ - -A := (half_le_self s.pos.le).trans_eq (neg_neg A).symm
  obtain ⟨hw₀,hg,hq⟩ := d.earlier_board_strength hx
  have hv : ‖x₀.2.1‖ ≤ 1 := by
    have hsqrt : 8 ≤ Real.sqrt A := (Real.le_sqrt (by norm_num) s.pos.le).mpr
      (by norm_num; linarith only [s.large])
    rw [Real.norm_of_nonneg hg.le]
    have hh : x₀.2.1 * Real.sqrt A ≤ 8 :=
      hx.strength.2.trans (by linarith only [Real.pi_le_four])
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact hh.trans hsqrt) (Real.sqrt_pos.mpr s.pos)
  have hres' : d.ThermalReserve 256 := hres d hw' hv
  obtain ⟨hdist,hchange,hlog⟩ := hT' N (by unfold N;linarith only [ht,Nat.lt_floor_add_one A])
  obtain ⟨hlog₁,hlog₂⟩ := max_le_iff.mp hlog
  refine ⟨d,hs,?_⟩
  intro k hk a₁ b₁ ha₁ hb₁ x X H'
  have hX := d.trial_budget_floor hw₀ hreg hg hq ha₁ hb₁
    (scale_floor h₂).1.le (Nat.floor_le s.pos.le) x
  have hD : 0 ≤ H' := nonneg_of_mul_nonneg_right hX.nn (pow_pos s.pos 6)
  have hq₀ := d.contact_q_positive hσ hk.le X hD hlog₁
  have hscale : Real.exp (-2*A) ≤ (A^v)⁻¹ := by
    rw [Real.rpow_neg s.pos.le,Real.rpow_natCast] at hsmall
    exact hsmall.trans (half_le_self (by have := s.pos; positivity))
  have hcrude : d.ShortPointOrders hσ X 128 (Real.exp ((historyExponent m+62)*A)*H') := (hV' N (by unfold N; linarith only [hV₁,Nat.lt_floor_add_one A])
    d hreg hw₀ hg hq ha₁ hb₁ x).1
  obtain ⟨happ,hh₀⟩ := hP₀ N (by unfold N;linarith only [hP₀',Nat.lt_floor_add_one A])
  have hmaj := d.mild_face_full_major hσ X uσ H' hk.le (fun {_} hi => d.contact_peak_finite hσ hcrude hi)
  have hhv : Real.exp (-2*A) ≤ (A^(v'+1))⁻¹ :=
    hscale.trans (by
      rw [←one_div, ←one_div]
      exact one_div_le_one_div_of_le (pow_pos s.pos _) (pow_le_pow_right₀
        (by linarith only [hA] : 1 ≤ A) (by unfold v v₀;omega)))
  refine ⟨hreg,by unfold N;linarith only [hA,Nat.lt_floor_add_one A],p.tiny,hK,hD,
    d.floor_le_paperMajor hk.le X hD hlog₁,hmaj,hq₀.2,hτ,hsep,hgreen,hhv,hfee,?_,
    hacc s,hh₀ d hw' hv X hX.global,hcrude,?_⟩
  · intro l hl
    refine (hguard d.room.self_of_nhds hx hrun l hl).trans (Real.exp_le_exp.mpr ?_)
    apply mul_le_mul_of_nonneg_right _ s.pos.le
    change -(1024*(frozenExponent q m.H K+64)+2) ≤ _
    linarith only [frozenExponent_history m K,historyExponent_nonneg m]
  intro y hl hu e
  have hfilter : d.FilteredAtEnd := ⟨Set.univ,hdg,permitted_univ m A P⟩
  obtain ⟨hs₁,hs₂⟩ := mild_trial_reduce hσ (e:=e) hk.le hD (happ d hreg hx hrun hfilter hk y hl hu e X hX)
  refine ⟨hs₁,hs₂,?_⟩
  have hdrop : ∀ {c : ℝ}, c ≤ A → d.SlidingCurrentSuppressed hσ X H' k e c v o →
      d.SlidingCurrentSuppressed hσ X H' k e 1 v₀ o := by
    intro c hc h u ι I T hI hT j hj hj' hj₀
    refine (h u I T hI hT hj hj' hj₀).mono ?_
    have hpos := s.pos
    refine (mul_le_mul_of_nonneg_right hc (mul_nonneg (by positivity) hq₀.1)).trans_eq ?_
    rw [one_mul,show v=v₀+1 from rfl,pow_succ]
    field_simp; ring
  rcases le_total (Real.exp y) ((⌊A⌋₊:ℝ)^t * Tangent.Radii.radius N A θ 0) with hstart | hcut₀
  · exact hdrop (by linarith only [hA] : (1:ℝ)+1 ≤ A)
      (hopen d hreg hx hrun hv hk e hl hu hstart hX hcrude hq₀.1 hq₀.2 hscale)
  refine hdrop hC₀ ?_
  have hn₂ : 2 ≤ N := by unfold N;linarith only [hA,Nat.lt_floor_add_one A]
  have hcut := (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (show 1 ≤ N by linarith only [hn₂]) (le_max_left (f+2) (2*(o₀+32))))
    (d.fit.pos (Nat.zero_le _)).le).trans hcut₀
  have hstart : A^(o₀+32)*Tangent.Radii.radius N A θ 0 ≤ Real.exp y := by
    have hAN : A ≤ N^2 := by
      have hh₁ : A < N+1 := Nat.lt_floor_add_one A
      nlinarith only [hn₂,hh₁]
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.pos.le hAN _)
      (d.fit.pos (Nat.zero_le _)).le) ?_
    rw [←pow_mul]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (show 1 ≤ N by linarith only [hn₂]) (le_max_right (f+2) (2*(o₀+32))))
      (d.fit.pos (Nat.zero_le _)).le).trans hcut₀
  obtain ⟨hregis,hzero⟩ := hV N (by unfold N;linarith only [hV₀,Nat.lt_floor_add_one A])
  obtain ⟨_,he⟩ := he hk y hl hu hcut
  obtain ⟨hy,hi,_⟩ := d.earlier_shot_horizon e hβ hk hl hu
  have hr₀ := (contact_rad_mono d.fit hreg (Nat.zero_le k) hk.le).trans hl
  obtain ⟨E,hE,hE',hpack,hgrad,hm,hdist⟩ := hdist d hreg hx hrun e hy hi hr₀
  obtain ⟨E₀,E₁,E₂,h₀',h₁,h₂',hcommon⟩ := he ha₁ hb₁ x
  obtain ⟨Y₀,hy₀,hv₀⟩ := hprice₀ d hk hres' X hX
  obtain ⟨Y₁,hy₁,hv₁⟩ := hprice₁ d hk hres' X hX
  obtain ⟨_,_,_,hc⟩ := hearly d le_rfl hreg hx hrun ha₁ hb₁ x
  obtain ⟨hpoint,_,_,ha⟩ := hdist ha₁ hb₁ x
  have hobs : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr (hy.trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.positive.le) s.pos.le))
  have hg' : x₀.2.1*N^(1:ℝ) ≤ A := by
    rw [Real.rpow_one]
    exact (mul_le_of_le_one_left (by linarith only [hn₂])
      (by simpa only [Real.norm_of_nonneg hg.le] using hv)).trans d.fit.low
  have hgood : MeasurableSet d.good := by
    rw [hs]
    exact d.room.self_of_nhds.safe_meas (s.scheduled d.fit d.small le_rfl).bound
  have hcand : historyExponent m = historyExponent (p.base φ) := p.candidate_history φ W B l i
  rw [←hcand] at hP
  refine d.sliding_immediate_release e hσ (K:=K) hy (by linarith only [hA]) hscale hD hq₀.1 hq₀.2
    hcrude hs (hguard d.room.self_of_nhds hx hrun) hD₀ hP hD' hP' hE hE' hm ?_
  refine d.sliding_immediate_post e hσ hκ hq₀.1 hgood hD₀ hD' ?_ ?current
  case current =>
    have hgate' := hgate d hx hrun
    rw [←hc'] at hgate'
    refine d.sliding_immediate_paid e hσ (J:=J) uσ hk hreg hn₂ hlog₁ hr (D:=r+20) (by omega)
      hφ hμ hl hu hobs hy hstart hκ (mul_nonneg hg.le (Real.rpow_nonneg
        (by linarith only [hn₂]) _)) hpack hg'
      ((d.room.self_of_nhds.safe_meas e.bound).inter hE.compl) hgrad hrate hgate'
      hX hpoint ?_ ?_
    · intro hz i k' hi hk' u
      simpa only [mul_zero] using hzero d hw' hv X (show ‖forward
        (Tangent.Radii.radius N A θ 0) x₀.2.1 X‖ ≤ 0 by rw [hz,norm_zero]) hi hk' e u
    · exact fun hV hF hn hL hU hτ => hregis d hreg hx hrun hV hF hn hk hL hU hτ
  refine d.sliding_before_recent hσ e hk hreg hlog₂ hl (by linarith only [hA]) hZ hκ hq₀.1
    (hchange d hk hreg hw' hl hu e X) ?_ hE hm ha
  have htop : Real.exp y ≤ Tangent.Radii.radius N A θ (Tangent.Radii.count N A θ) :=
    hu.trans (contact_rad_mono d.fit hreg hk le_rfl)
  have hcommon' := brief_local_common h₂ hZ hG' hcommon hv₀ hv₁
  have h₅ := d.sliding_masked_earlier hσ hk e hl htop hD hG' (d.sliding_lens_panel hσ hc hD hZ g a)
    hcommon' h₀' h₁ h₂' (hy₀.limit (by decide)) (hy₁.limit (by decide))
  intro u ι I U hI hU
  obtain ⟨Y,hY,hY'⟩ := h₅ u I U hI hU
  exact ⟨Y,hY.mono (hprice _ _ hq₀.1 hq₀.2),hY'⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end

