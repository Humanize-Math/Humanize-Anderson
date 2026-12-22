import PaperAlignment.PowerLensContactRemainder
import PaperAlignment.PowerLensContactDistant

/-! Both deterministic coefficient maps for the tested earlier part, on the constructed physical board. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensContactActual : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 9200000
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

/-- The actual weighted earlier-boundary integrals are suppressed at order 128
    on the same board, including any polynomial union of later scale events. -/
theorem T_supp_before_recent (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) {H : ℝ} (hH : 0 ≤ H)
    {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) :
    letI : HeatRatio := ⟨σ,hσ,uσ.trans (by norm_num)⟩
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup)
        (K : ℝ),
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/5000 →
      ∀ {M : ℝ}, 0 < M → ∀ Z : ℝ, 30 ≤ Z →
      let f := largePower θ (chosenPower Z) (2*n)
      Z < (f:ℝ) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ v o : ℕ,
        ∀ᶠ A in atTop, ∃ s : Gauge W φ m B A,
          ∀ {x₀ : State}, Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) →
          let N := (⌊A⌋₊:ℝ)
          ∃ d : Board s (-A,x₀,0) N θ M,
          d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) ∧
          ∃ D D' : Set (ℕ → Ω),
          MeasurableSet D ∧ (ν₀).real D ≤ 2*Real.exp (-H*A) ∧
          MeasurableSet D' ∧ (ν₀).real D' ≤ 3*Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A) ∧
          ∀ {k : ℕ} (hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
          ∃ (e : s.Shot y) (E : Set (ℕ → Ω)), MeasurableSet E ∧
          (ν₀).real E ≤ Real.exp (-256*(2*(frozenExponent q m.H K*A))) ∧
          ∀ {a₁ b₁ : ℝ}, |a₁| ≤ A → |b₁| ≤ A → ∀ x : TangentV,
            let X := Tangent.Match.trial a₁ b₁ x₀.2.1 x
            let H := trialInput x₀.2.1 (⌊A⌋₊:ℝ) x
            d.BeforeRecent hσ X H k e C v o D D' E := by
  letI : HeatRatio := ⟨σ,hσ,uσ.trans (by norm_num)⟩
  have hT := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [T_supp_early_rows hσ uσ W φ,T_supp_distant_motions hσ uσ W φ] with β hβ₁ hβ₂
  obtain ⟨p,c,hc,hpr⟩ := hβ₁
  obtain ⟨p₂,c₂,hc₂,hpr₂⟩ := hβ₂
  filter_upwards [Gauge.exists_large (β:=β) W φ,p.sensorSetup φ W,brief_warm_physical W φ p.tiny hH,
    eventually_gt_atTop (0:ℝ),hpr,hpr₂] with B hg hs hp hb hpr hpr₂
  obtain ⟨l⟩ := Alarm.Direct.exists_list
  obtain ⟨i,⟨hc,_⟩,⟨_,γ,hγ,hearly⟩,_,γ₂,hγ₂,hdist⟩ := ((Trajectory.Chart.calibrated_heat φ W p hT le_rfl hb l).and ((hpr l).and (hpr₂ l))).exists
  let q := p.heatSeed φ W B
  let m := p.heatCandidate φ W B l i
  have hh : 103 < m.H := by unfold m; rw [hc.score]; norm_num
  have hδ : q.δ ≤ β := hc.gap.le
  obtain ⟨family⟩ := hc.family
  have hM := hg q m hc.step
  let K := p.weightBound φ
  have hs := hs l i
  obtain ⟨a,G,L,C₀,hG,hL,hC,hp⟩ := hp q m hs family hh hδ
  refine ⟨q,m,K,?_⟩
  filter_upwards [hp,hearly,hdist] with R hp hearly hdist
  filter_upwards [hp,eventually_gt_atTop (0:ℝ),hearly,hdist] with J hp hJ hearly hdist
  obtain ⟨n,he⟩ := hp
  refine ⟨n,?_⟩
  intro θ hθ hθ' M hM' Z hZ f
  refine ⟨large_exponent _ _ _,?_⟩
  obtain ⟨g₀⟩ := brief_full_rule q hσ uσ
  let g := g₀.single
  have hG' : 0 ≤ focusGrowth q.setup.M G L C₀ n := by
    have := q.setup.nonneg
    have := zero_le_one.trans hG
    have := zero_le_one.trans hL
    unfold focusGrowth focusMultiplier focusFactor
    positivity
  obtain ⟨C,hC,hprice⟩ := contact_price_paid hσ uσ g a n hG'
  refine ⟨C+1,by linarith only [hC],?_⟩
  intro v o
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
  filter_upwards [hM,Gauge.rooms_of_safe W φ m B (2*J) hM (by positivity),
    eventually_ge_atTop (N₀+1),eventually_ge_atTop (10:ℝ),eventually_ge_atTop (T+1),
    eventually_ge_atTop (256:ℝ),hprice v] with A hg hr h₁ h₂ ht hA hprice
  obtain ⟨s⟩ := hg
  refine ⟨s,?_⟩
  intro x₀ hx hrun N
  have hn : N₀ ≤ N := by unfold N;linarith only [h₁,Nat.lt_floor_add_one A]
  have hw : ∀ᶠ u in 𝓝 (-A,x₀,(0:State)), s.Room u := hr s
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
  obtain ⟨D,D',hD,hP,hD',hP',he⟩ := he d hreg hx hrun hs.subset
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
  refine ⟨d,hs,D,D',hD,hP,hD',hP',?_⟩
  intro k hk y hl hu hcut
  obtain ⟨e,he⟩ := he hk y hl hu hcut
  obtain ⟨hy,hi,_⟩ := d.earlier_shot_horizon e hβ hk hl hu
  have hr₀ := (contact_rad_mono d.fit hreg (Nat.zero_le k) hk.le).trans hl
  obtain ⟨E,hE,hE',hm,hdist⟩ := hdist d hreg hx hrun e hy hi hr₀
  refine ⟨e,E,hE,hE',?_⟩
  intro a₁ b₁ ha₁ hb₁ x X H'
  have hX := d.trial_budget_floor hw₀ hreg hg hq ha₁ hb₁
    (scale_floor h₂).1.le (Nat.floor_le s.pos.le) x
  obtain ⟨E₀,E₁,E₂,h₀',h₁,h₂',hcommon⟩ := he ha₁ hb₁ x
  obtain ⟨Y₀,hy₀,hv₀⟩ := hprice₀ d hk hres' X hX
  obtain ⟨Y₁,hy₁,hv₁⟩ := hprice₁ d hk hres' X hX
  have hD : 0 ≤ H' := nonneg_of_mul_nonneg_right hX.nn (pow_pos s.pos 6)
  obtain ⟨_,_,_,hc⟩ := hearly d le_rfl hreg hx hrun ha₁ hb₁ x
  obtain ⟨_,_,_,ha⟩ := hdist ha₁ hb₁ x
  have hq₀ := d.contact_q_positive hσ hk.le X hD hlog₁
  refine d.before_recent hσ e hk hreg hlog₂ hl hA hZ hκ hq₀.1
    (hchange d hk hreg hw' hl hu e X) ?_ hE hm ha
  have htop : Real.exp y ≤ Tangent.Radii.radius N A θ (Tangent.Radii.count N A θ) :=
    hu.trans (contact_rad_mono d.fit hreg hk le_rfl)
  have hcommon' := brief_local_common h₂ hZ hG' hcommon hv₀ hv₁
  have h₅ := d.masked_earlier hσ hk e hl htop hD hG' (d.lens_panel hσ hc hD hZ g a)
    hcommon' h₀' h₁ h₂' (hy₀.limit (by decide)) (hy₁.limit (by decide))
  intro u ι I U hI hU
  obtain ⟨Y,hY,hY'⟩ := h₅ u I U hI hU
  exact ⟨Y,hY.mono (hprice _ _ hq₀.1 hq₀.2),hY'⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end

