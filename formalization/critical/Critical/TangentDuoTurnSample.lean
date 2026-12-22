import Critical.TangentDuoPlateInput
import Critical.TangentDuoTurnVacant

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance turnUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}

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

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard

variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

local notation "last" => s.grid.firstFace (-β*A)

local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance turnUnitSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance turnUnitBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}

open Tangent.Match
variable {E : Set (ℕ → Ω)} {D χ u₀ : ℝ} {n o : ℕ}

local notation "Z₀" => ℕ → Ω
variable {f r : ℕ}

local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h
local notation "rad" => b.grid.scale
local notation "front" => (level) (k+1)
local notation "before" => (level) k
local notation "openTime" => s.grid.t ((front)+1)
local notation "span" => 80+2+2*(4*n)


open PlatePulse
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "end₁" => (level) (j+1)
local notation "S₁" => h.safe (end₁)
local notation "k₀" => b.panelIndex j i
local notation "rk" => s.flat_shot b.grid k
local notation "time₁" => b.grid.atTime k
local notation "tube" => A^2*(rad k)


local notation "pay" => Shot.factor A (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X
local notation "vr" => forward (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X
local notation "sold" => b.earlierMark k X (vr) (pay) (rk)




omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem turn_tube (hA : 16 ≤ A) (hlast : l+1 = end₁) (hk : k ≤ j+1) :
    A^2*(tube) ≤ A^30*((2/5*sensorRadius s l)/4) := by
  have ha := s.pos
  have hx : rad k ≤ 2*Real.sqrt (s.grid.t (l+1)) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,Real.sq_sqrt (s.grid.pos _).le]
    exact (b.turn_half hlast hk).trans (mul_le_mul_of_nonneg_right
      (by norm_num) (s.grid.pos _).le)
  have hpow : 20 ≤ A^6 := by
    have hu : 1 ≤ A := by linarith
    have hv := le_self_pow₀ (n:=5) hu (by decide)
    rw [show A^6=A^5*A by ring]
    nlinarith only [hA,hv,mul_le_mul_of_nonneg_right hv ha.le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (sq_nonneg A))
    (sq_nonneg A)).trans ?_
  unfold sensorRadius
  calc
    _ = 20*(A^4*(Real.sqrt (s.grid.t (l+1))/10)) := by ring
    _ ≤ A^6*(A^4*(Real.sqrt (s.grid.t (l+1))/10)) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by field_simp; ring

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem turn_time (hj : j < b.grid.part.count)
    (hl : l ∈ b.faces j) (hlast : l+1 = end₁)
    (hk : k ≤ j+1) (hi : b.Distant k l o i)
    (hrel : s.grid.t (l+1) ≤ A^46 * rad k^2)
    (hθ : θ ≤ 1) (hA : 1 ≤ Real.log A) :
    (k₀) < k ∧ j ≤ k + layers θ (46+o) ∧
      (time₁) ≤ b.grid.atTime (k₀) + (46+o+2:ℕ)*Real.log A := by
  rcases hk.eq_or_lt with rfl | hk'
  · have ht := b.turn_before hi
    have hb : (k₀) < j+1 := Nat.lt_succ_of_le (b.panel_index_base j i).1
    have hm : s.grid.t (l+1) ≤ A^o*s.grid.t (i+1) := by
      rw [hlast]
      have hx := (s.grid.onArc (s.flat_shot b.grid (j+1)).bound (s.flat_shot b.grid (j+1)).arc).before
      exact hx.trans
        (by
          change RealAxis.HeatSymbol.time (-(b.grid.atTime (j+1))) ≤ _
          rw [RealAxis.HeatSymbol.time,neg_neg]
          exact hi.2.2.2.2)
    have hspan := b.panel_index_span hj hl ht hm hθ hA
    have hrad : Real.exp (b.grid.atTime (j+1)) ≤ 2*Real.exp (s.grid.logPoint (l+1)) := by
      rw [Mesh.logPoint,min_eq_left (show l+1 ≤ s.grid.k by
        rw [hlast]; exact (s.flat_shot b.grid _).bound),
        Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _))]
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt (s.grid.pos _).le]
      exact (b.turn_half hlast (k:=j+1) le_rfl).trans (mul_le_mul_of_nonneg_right
        (by norm_num) (s.grid.pos _).le)
    have hwidth := Real.exp_le_exp.mp (hrad.trans
      (show 2*Real.exp (s.grid.logPoint (l+1)) ≤ Real.exp (1+s.grid.logPoint (l+1)) by
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp 1])
          (Real.exp_pos _).le))
    refine ⟨hb,by omega,?_⟩
    push_cast at hspan ⊢
    linarith only [hspan,hwidth,hA]
  exact b.distant_time hj hl (Nat.le_of_lt_succ hk') hi hrel hθ hA

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem turn_knot (hi : i+1 < s.grid.k) :
    h.contact (s.full_trial hi).bound (s.full_trial hi).arc =
      h.contact (Nat.lt_of_succ_lt hi).le (s.grid.arc_right i) := by
  have hu {l m : ℕ} (e : l = m) (hl : l ≤ s.grid.k) (hm : m ≤ s.grid.k)
      (ht : s.grid.logPoint (i+1) ∈ s.grid.arc l) (ht' : s.grid.logPoint (i+1) ∈ s.grid.arc m) :
      h.contact hl ht = h.contact hm ht' := by subst m; rfl
  exact hu (first_full s hi) _ _ _ _

set_option maxHeartbeats 1300000 in
theorem turn_sample
    (hd : DecisionJets W φ m B) (hd' : CommonDecision h)
    (hβ₀ : β ≤ 1/100000000) (hl : l ∈ b.faces j) (hlend : l+1 = end₁) (hk : k ≤ j+1) (hi : b.Distant k l o i)
    (hi' : i+1 < s.grid.k)
    (hsl : Alarm.Thermal.Slender (time₁)) (hwide : tube ≤ 1)
    {ε U D' κ' : ℝ} {w₁ : ℕ}
    (he : 0 ≤ ε) (hu : 0 ≤ U) (hp : FrozenWindow s o n U K (c+42) C ε D' κ' w₁)
    (ha : 0 < a) {γ L : ℝ} (hL : 0 < L) (hγ : 0 < γ) (g : LegRule q)
    (h₁ : c+42 ≤ g.γ*A) (h₂ : c+42 ≤ γ*A) (h₃ : pressure m g L ≤ A)
    (hw : ∀ z y, WarmLeg (h.contact (rk).bound (rk).arc) z y A L γ)
    (ht : 1/(s.grid.t (i+1)) ≤ Real.exp (3*A))
    (hs : (ν₀).real (S₁)ᶜ ≤ Real.exp (-256*((c+64)*A)))
    (hr : 0 < sensorRadius s l) (hr' : sensorRadius s l/4 ≤ 1)
    (hA : 16 ≤ A) (hβ : 4/β^2 ≤ Real.exp A)
    (hcount : (s.grid.k:ℝ)+1 ≤ Real.exp (2*A)) (hacc : s.Account (Real.exp (2*A)))
    (hc : 20 ≤ c) (hv : ‖v‖ ≤ Real.exp (8*A)*a)
    (hbig : b.PanelWide (k₀) X v a (Real.exp A*a) c)
    (hview :
      let y := s.full_trial hi'
      let d := h.contact y.bound y.arc
      let T := b.earlierMark (k₀) X v a y
      Nonempty (View P d T (S₁) a (A^2*H/a) (Real.exp ((c+14)*A))) ∧
        Close W d T (S₁) a (sensorRadius s l) (Real.exp (-39*A)))
    (hticket :
      let d := h.contact (Nat.lt_of_succ_lt hi').le (s.grid.arc_right i)
      let T := fun z => sandwich d z v.2.1 (b.earlierJet (k₀) X v a i z)
      ∀ p : View P d T (S₁) a (A^2*H/a) (Real.exp ((c+14)*A)),
      Close W d T (S₁) a (sensorRadius s l) (Real.exp (-39*A)) → 0 < a → MeasurableSet (S₁) →
      0 < sensorRadius s l → sensorRadius s l/4 ≤ 1 →
      (ν₀).real (S₁)ᶜ ≤ Real.exp (-256*((c+64)*A)) →
      0 < (tube) → A^2*(tube) ≤ A^30*((2/5*sensorRadius s l)/4) → (tube)^2 ≤ A^(o+4)*d.S →
      1/d.S ≤ Real.exp (3*A) →
      ∀ Z : (ℕ → Ω) → ℝ, Bound ν₀ 256 Z (Real.exp ((c+6)*A)) →
      ∀ x : UnitTorus, Allowance W (sensorRadius s l) 128 (p.due o n A (tube) g.κ (c+42) Z x)
        (A^(ticket o n)*H/a) (Real.exp ((c+16)*A)) 0 (Real.exp (-33*A))) :
    b.Sampled j k l i n o X v a H c := by
  let d := h.contact (Nat.lt_of_succ_lt hi').le (s.grid.arc_right i)
  have ht₀ : d.S = s.grid.t (i+1) := by
    change RealAxis.HeatSymbol.time (-(s.grid.logPoint (i+1))) = _
    rw [RealAxis.HeatSymbol.time,neg_neg,Mesh.logPoint,min_eq_left hi'.le,
      Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _)),Real.sq_sqrt (s.grid.pos _).le]
  have hvol := b.turn_tube hA hlend hk
  have hleft := b.terminal_levels hk
  have ht' : 1/d.S ≤ Real.exp (3*A) := by rwa [ht₀]
  have hind := b.recorded_level hl (b.turn_before hi) hi.1
  have hfull := turn_knot (h:=h) hi'
  have hT : b.earlierMark (k₀) X v a (s.full_trial hi') =
      fun z => sandwich d z v.2.1 (b.earlierJet (k₀) X v a i z) := by
    funext z
    have he := b.earlier_face hi' (hd'.face i _) (k₀) X v a z
    rw [hd'.face i _] at he
    exact he.symm
  dsimp only at hview
  rw [hfull,hT] at hview
  obtain ⟨⟨p⟩,hp'⟩ := hview
  obtain ⟨Z,hZ,hz⟩ := PanelWide.all_costs b hbig hc ha hv hA hβ hcount hacc (s.full_trial hi')
    (by rwa [hfull])
  rw [hT] at hz
  have hB := (s.flat_shot b.grid (j+1)).bound
  have hj : (before) < s.grid.k := b.panel_bound hβ₀ k
  have hs₀ := h.safe_meas hB
  have hn := s.pos
  have ht₁ : 0 < (rad k) := Real.exp_pos _
  have hgap := hi.2.2.2.1
  have hcmp := hi.2.2.2.2
  have hu' : 4*s.grid.t (i+1) ≤ (rad k)^2 := by
    refine (mul_le_mul_of_nonneg_right ?_ (s.grid.pos _).le).trans hgap
    exact (by linarith only [hA] : (4:ℝ) ≤ A).trans (le_self_pow₀ (by linarith) (by decide))
  have hr₂ : (tube)^2 ≤ A^(o+4)*d.S := by
    rw [ht₀]
    exact (show (tube)^2 = A^4 * (rad k)^2 by ring).le.trans
      ((mul_le_mul_of_nonneg_left hcmp (by positivity : 0 ≤ A^4)).trans_eq (by rw [pow_add];ring))
  have hpay := hticket p hp' ha hs₀ hr hr' hs (by positivity) hvol hr₂ ht' Z hZ
  have hrestart := p.restart hi.2.1 hj (rk).arc hcmp hu' hsl hwide he hu hp hleft
    (hd'.face i _) hd'.mask ha hL hγ g h₁ h₂ h₃ v (fun z i => b.earlierJet (k₀) X v a i z)
  have hfollow := b.posted_follows (i:=i) (k:=(k₀)) hd (hd'.jet v) X a (rk).bound
    (fun u hu => b.terminalMotion_off X (hind.le.trans hu))
  have hf := (ae_restrict_iff' (h.safe_meas (rk).bound)).mp hfollow
  intro x
  refine ⟨_,hpay x,?_⟩
  filter_upwards [hrestart,hf,hz] with z hres hfol hzz
  intro hzs hcloud hquiet q₁ hy hz'
  have hy₀ := hres hzs hcloud (hfol (Shot.later_safe h hleft hzs))
    (hw z) (Z z) hzz.1 hzz.2.1 hzz.2.2 x hquiet q₁ hy hz'
  exact hy₀.trans (mul_le_mul_of_nonneg_left
    ((p.due_ge o n hn.le (tube) g.κ (c+42) Z x z).trans (le_abs_self _)) ha.le)

/-- The selected aperture can be charged to the last macroscopic reading
before it. No denominator of a later reading is needed. -/
theorem turn_readings (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hd : DecisionJets W φ m B) (hβ : β ≤ 1/100000000)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hc : 20 ≤ c) (n o : ℕ)
    (hwin : FrozenPrepared W φ m B (c+42)) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {h : s.Room w}
      {D₀ : ℝ} (b : FlatBoard h θ D₀),
      A ≤ -w.1 → CommonDecision h → ∀ {H : ℝ} {X : Column} {j l : ℕ},
      j < b.grid.part.count → l ∈ b.faces j → l+1 = s.grid.firstFace (b.grid.atTime (j+1)) →
      let v := forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X
      let a := Shot.factor A (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X
      a ≤ H → ‖v‖ ≤ Real.exp (8*A)*a →
      (∀ k ≤ j, b.observedDepth k X (s.flat_shot b.grid k) ≤ H) →
      (∀ k, b.EarlierSize k X v a (Real.exp A*a) (2*historyExponent m+60)) →
      (∀ k, b.PanelWide k X v a (Real.exp A*a) c) →
      (ν₀).real (h.safe (s.grid.firstFace (b.grid.atTime (j+1))))ᶜ
        ≤ Real.exp (-256*((c+64)*A)) →
      ∀ k ≤ j+1, ∀ i, b.Distant k l o i → b.Sampled j k l i n o X v a H c := by
  obtain ⟨U,K,C,hu,hprice⟩ := hwin
  obtain ⟨g⟩ := leg_rule q
  obtain ⟨L,γ,hL,hγ,hn⟩ := Room.warm_legs q
  obtain ⟨U₀,hread⟩ := recorded_read q
  filter_upwards [hprice o n,plate_view W φ m B hd hβ hθ hθ' c,
    density_ticket (P:=P) (W:=W) (β:=β) c o n g.hκ,
    (tendsto_id.const_mul_atTop g.hγ).eventually (eventually_ge_atTop (c+42)),
    (tendsto_id.const_mul_atTop hγ).eventually (eventually_ge_atTop (c+42)),
    eventually_ge_atTop (pressure m g L),
    eventually_ge_atTop U₀,eventually_ge_atTop (16:ℝ),eventually_ge_atTop (q.setup.loss.K+1),
    eventually_ge_atTop (Real.exp 2 * (8*(2+1+B+1))),
    eventually_ge_atTop (2*Real.pi/β),account W φ m B,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (4/β^2)),
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2:ℕ):ℝ) β q.beta).eventually
      (ge_mem_nhds zero_lt_one),
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2:ℕ):ℝ) 1 zero_lt_one).eventually
      (ge_mem_nhds zero_lt_one)] with A hprice hview hticket h₁ h₂ h₃ h₀ hA hK hB hπ hacc h₄ ht ht'
  intro s w h D₀ b hw hc₀ H X j l _hj hl hlend v a hH hv hobs hY hZ hsafe k hk i hi
  have ha := s.pos
  have ha₁ : 1 ≤ A := by linarith only [hA]
  have hB' := hB.trans (le_self_pow₀ ha₁ (by decide : (2:ℕ) ≠ 0))
  rw [Real.rpow_natCast] at ht
  rw [Real.rpow_natCast,neg_one_mul,Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)] at ht'
  have htube : A^2*b.grid.scale k ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (b.grid.interval k).2) (sq_nonneg _)).trans ht
  obtain ⟨ε,D,κ,n₀,he,hp⟩ := hprice s
  have ha' : 0 < a := Shot.factor_pos _ _ _ _
  have hH₀ := ha'.le.trans hH
  have hslender {y : ℝ} (hy : y ≤ -β*A) := plate_slender q.beta ha hπ hy
  have hsl := hslender (b.grid.interval k).2
  obtain ⟨_,hright⟩ := Finset.mem_Ico.mp hl
  have hi₀ := b.turn_before hi
  have hl' : l < s.grid.k := hright.trans_le (s.flat_shot b.grid (j+1)).bound
  have hi' : i+1 < s.grid.k := (show i+1 ≤ l from hi₀).trans_lt hl'
  have ht₀ := plate_inverse (s:=s) hi' hB' ht'
  have hr : 0 < sensorRadius s l := by
    unfold sensorRadius
    have := s.grid.pos (l+1)
    positivity
  have hr₀ : sensorRadius s l/4 ≤ 1 := by
    refine (div_le_one (by norm_num : (0:ℝ) < 4)).mpr (le_trans ?_ (by norm_num : (1:ℝ) ≤ 4))
    unfold sensorRadius
    exact (div_le_one (by positivity)).mpr (le_trans
      (Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hl').trans_eq (one_pow _).symm⟩)
      (one_le_pow₀ ha₁))
  refine b.turn_sample hd hc₀ hβ hl hlend hk hi hi' hsl htube he hu hp ha' hL hγ g
    h₁ h₂ h₃ (hn h (s.flat_shot b.grid k).bound (s.flat_shot b.grid k).arc hsl) ht₀ hsafe hr hr₀ hA h₄ ?_ (hacc s) hc hv (hZ _) ?_ ?_
  · have hq : (s.grid.k:ℝ) ≤ q.setup.loss.K*A := s.grid.count
    refine le_trans (b:=A^2) ?_ (ht'.trans (Real.exp_le_exp.mpr (by linarith only [ha])))
    linarith only [ha₁,hq,mul_le_mul_of_nonneg_right hK ha.le]
  · have hh := b.recorded_level hl hi₀ hi.1
    have hh₁ := (b.panel_index_base j i).1
    have hobs' := (hobs _ hh₁).trans (le_mul_of_one_le_left hH₀ ha₁)
    have hobs'' := (b.observedDepth_iff _ X (s.flat_shot b.grid _) (rfl : forward
      (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X = v) (mul_nonneg ha.le hH₀)).mp hobs'
    have hstarted := hread b (d₀:=2) h₀ hH₀ le_rfl (fun {_} => hslender) hi' hh hobs''
    refine hview b hw hl hi₀ hi' le_rfl hi.2.2.1 ha' (hY _) (hZ _) ?_
    intro z
    exact (hstarted z).mono_measure (Measure.restrict_mono (Shot.later_safe _ (by
      rw [s.first_full hi']
      exact (hi₀.trans hright).le)) le_rfl)
  · exact fun p => hticket p

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
