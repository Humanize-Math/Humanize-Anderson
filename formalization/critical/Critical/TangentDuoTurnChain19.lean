import Critical.TangentDuoTurnFar
import Critical.TangentDuoTurnCash
import Critical.TangentDuoPlateChain

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance turnChain19Fact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance turnChain19Space : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance turnChain19Borel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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



private theorem turn_forward19 (A a g : ℝ) (X : Column) :
    ‖forward a g X‖ ≤ Real.exp (8*A)*Shot.factor A a g X := by
  unfold Shot.factor
  split
  · rename_i h
    rw [h,norm_zero]
    positivity
  rw [mul_comm,←div_le_iff₀ (Real.exp_pos _)]
  exact le_max_right _ _


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem turn_last_face19 (hj : j < b.grid.part.count) (hθ : θ ≤ 1/50000)
    (hr : 1 ≤ θ*Real.log A) :
    ∃ l ∈ b.faces j, l+1 = end₁ ∧
      s.grid.t (l+1) ≤ A*rad j^2 ∧
      sensorRadius s l ≤ rad j / A^19 := by
  have ha := s.pos
  have h₀ : 1 ≤ A := by linarith only [s.large]
  have hnext : s.grid.t (end₁) ≤ (rad (j+1))^2 := by
    have hh := (s.grid.onArc (s.flat_shot b.grid (j+1)).bound (s.flat_shot b.grid (j+1)).arc).before
    change s.grid.t (end₁) ≤ RealAxis.HeatSymbol.time (-(b.grid.atTime (j+1))) at hh
    rw [RealAxis.HeatSymbol.time,neg_neg] at hh
    exact hh
  have hrad (i : ℕ) : (b.front i).S = (rad i)^2 := by
    rw [b.front_time,two_mul,Real.exp_add]
    exact (sq _).symm
  have hl : (level) j < (end₁) := by
    by_contra! hle
    have he := le_antisymm hle (b.terminal_levels (Nat.le_succ j))
    have ht := (s.grid.onArc (s.flat_shot b.grid (j+1)).bound (s.flat_shot b.grid (j+1)).arc).after
    have ht' := ht.trans (mul_le_mul_of_nonneg_right
      (show 1+10*q.setup.δ/2 ≤ 2 by linarith only [q.setup.step,q.setup.small]) (s.grid.pos _).le)
    change RealAxis.HeatSymbol.time (-(b.grid.atTime (j+1))) ≤ 2*s.grid.t (s.grid.firstFace (b.grid.atTime (j+1))) at ht'
    rw [RealAxis.HeatSymbol.time,neg_neg,he] at ht'
    have h₁ := (s.grid.onArc (s.flat_shot b.grid j).bound (s.flat_shot b.grid j).arc).before
    change s.grid.t ((level) j) ≤ RealAxis.HeatSymbol.time (-(b.grid.atTime j)) at h₁
    rw [RealAxis.HeatSymbol.time,neg_neg] at h₁
    have hx := (b.front_ratio hj hr hθ).1
    rw [hrad,hrad] at hx
    change 4*(Real.exp (b.grid.atTime j))^2 ≤ (Real.exp (b.grid.atTime (j+1)))^2 at hx
    linarith only [hx,h₁,ht',s.grid.pos ((level) j)]
  have hs : s.grid.t (end₁) ≤ A*rad j^2 := by
    have hx := (div_le_iff₀ (b.front j).positive).mp ((b.front_ratio hj hr hθ).2.trans
      (Real.rpow_le_self_of_one_le h₀ (by norm_num)))
    rw [hrad,hrad] at hx
    exact hnext.trans hx
  let l := (end₁)-1
  have he : l+1 = end₁ := Nat.sub_add_cancel (Nat.zero_lt_of_lt hl)
  refine ⟨l,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,he,by rwa [he],?_⟩
  unfold sensorRadius
  rw [he]
  have hrad₀ : 0 < rad j := Real.exp_pos _
  have hx : Real.sqrt (s.grid.t (end₁)) ≤ A * rad j := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,hs.trans ?_⟩
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h₀ (by decide)) (sq_nonneg _)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans
    ((show A * rad j * A^19 = rad j * A^20 by ring).le.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₀ (by decide)) hrad₀.le))


set_option maxHeartbeats 2600000 in
theorem turn_chain19 {u : ℝ} (g : SensorSetup W φ m B K u)
    (hd : DecisionJets W φ m B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hh : 103 < m.H)
    (hβ : β ≤ 1/100000000) (hθ : 0 < θ) (hθ' : θ ≤ 1/5000000000)
    (hn : 0 < n) (ho : 80+2+2*(4*turnSites n)+46 ≤ o) :
    ∃ D : ℕ, ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
    {h : s.Room (-A,x,0)} {D₀ : ℝ} (b : FlatBoard h θ D₀),
    |D₀| ≤ A → CommonDecision h → ‖x.2.1‖ ≤ 1 →
    (∀ i ≤ s.grid.firstFace (-β*A), (ν₀).real (h.safe i)ᶜ ≤ Real.exp (-(crudePrice m+2)*A)) →
    (∀ i ≤ s.grid.firstFace (-β*A), (ν₀).real (h.safe i)ᶜ ≤ Real.exp (-(restartPrice m K + 2)*A)) →
    ∀ {E : Set (ℕ → Ω)} {χ₁ : ℝ}, PanelSurvey h o n u χ₁ (frozenExponent q m.H K+60) E →
    (∀ k ≤ b.grid.part.count,
      h.TerminalPolynomial (h.contact (s.flat_shot b.grid k).bound (s.flat_shot b.grid k).arc)
        (s.grid.firstFace (b.grid.atTime k)) (frozenExponent q m.H K)) →
    ∀ {H G : ℝ} {X : Column},
    let v := forward (Tangent.Radii.radius A A θ 0) x.2.1 X
    let a := Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X
    ‖v‖ ≤ Real.exp (7*A)*H → a ≤ H → a ≤ G → H ≤ A*G →
    ∀ j < b.grid.part.count,
      (∀ k ≤ j, b.observedDepth k X (s.flat_shot b.grid k) ≤ H) →
      (∀ i ≤ j, 1/(4*A) ≤ |(s.flat_shot b.grid i).denominator h|) →
      A^(o+2)*s.startTime ≤ (Real.exp (b.grid.atTime j))^2 →
      ∃ ρ : ℝ, ρ ≤ Real.exp (b.grid.atTime j)/A^19 ∧
        b.TurnPieces j X ρ G (frozenExponent q m.H K+1) D := by
  let c := frozenExponent q m.H K - 16
  have hc : 45 ≤ c := by
    unfold c
    linarith only [frozenExponent_history m K,historyExponent_nonneg m]
  obtain ⟨κ,hκ,hscene⟩ := Room.scheduled_aperture q Ω
  obtain ⟨D,hgrowth⟩ := turn_growth θ o (turnSites n)
  refine ⟨D,?_⟩
  obtain ⟨L,γ,hL,hγ,hleg⟩ := Room.warm_legs q
  filter_upwards [hgrowth,hscene,turn_cost hκ (c+6) 30,Board.switch_ready W φ m B,
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(5:ℕ):ℝ) β q.beta).eventually
      (ge_mem_nhds zero_lt_one),
    turn_readings W φ m B hd hβ hθ (hθ'.trans (by norm_num)) (by linarith only [hc] : 20 ≤ c)
      (turnSites n) o (g.plate_window family),
    panel_tight W φ m B g.localized,
    terminal_size W φ m B hnorm (by linarith only [hh]),
    eventual_price (cutRadius o+1) 60,account W φ m B,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1/θ)),
    (tendsto_id.const_mul_atTop hγ).eventually (eventually_ge_atTop (c+51)),
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(12:ℕ):ℝ) 1 zero_lt_one).eventually
      (ge_mem_nhds zero_lt_one),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (3*L^2)),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (4/β^2)),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop Reading.report_bound.choose),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (Reading.report_bound.choose*(4/β^2))),
    eventually_ge_atTop (Real.exp 2 * (8*(2+1+B+1))),
    eventually_ge_atTop (32769:ℝ),eventually_ge_atTop (q.setup.loss.K+1),
    eventually_ge_atTop (4*φ.radius),eventually_ge_atTop (2*m.d.φ.radius),
    eventually_ge_atTop m.dependency,eventually_ge_atTop (2*Real.pi/β)]
    with A hprice hscene₀ hcost hready hsmall hsamp hwide hsize hgate hacc hlog hlog' hγ' h₁ hL' h₂ h₃ h₄ hB hA hK hφ hm hdep hπ
  intro s x h D₀ b hD hd' h₀ hs hsafe E χ₁ hsurvey henergy H G X v a hv hH hG hAG j hj hobs hp hafter₀
  have ha := s.pos
  have ha₁ : 1 ≤ A := by linarith only [hA]
  have ha' : 0 < a := Shot.factor_pos _ _ _ _
  have hH₀ := ha'.le.trans hH
  have hF : |a| ≤ H := by rwa [abs_of_pos ha']
  have hv₀ : ‖v‖ ≤ Real.exp (8*A)*a := turn_forward19 A _ _ X
  have hw : A ≤ -(-A,x,(0:State)).1 := (neg_neg A).ge
  have hv' : ‖v‖ ≤ Real.exp (7*A)*(Real.exp A*a) := by
    rw [←mul_assoc,←Real.exp_add,show 7*A+A=8*A by ring]
    exact hv₀
  have hF' : |a| ≤ Real.exp A*a := by
    rw [abs_of_pos ha']
    exact le_mul_of_one_le_left ha'.le (Real.one_le_exp_iff.mpr ha.le)
  have hbig := hwide b (mul_pos (Real.exp_pos _) ha').le h₀ (X:=X) hv' hF'
  have hhigh := hsize b (mul_pos (Real.exp_pos _) ha').le h₀ (X:=X) hv' hF'
  have hlow := hsize b hH₀ h₀ (X:=X) hv hF
  have hlast (k : ℕ) (hk : k ≤ b.grid.part.count) :
      s.grid.firstFace (b.grid.atTime k) ≤ s.grid.firstFace (-β*A) := by
    have hh := b.terminal_levels hk
    change _ ≤ s.grid.firstFace (b.grid.atTime b.grid.part.count) at hh
    rwa [b.grid.last] at hh
  have hs₁ := hsafe _ (hlast _ hj)
  have hs₂ : -(restartPrice m K + 2)*A ≤ -256*((c+65)*A) := by
    change -(1024*(frozenExponent q m.H K+64)+2)*A ≤ _
    unfold c
    linarith only [mul_nonneg (frozenExponent_nonneg m K) ha.le,ha]
  have hs' := hs₁.trans (Real.exp_le_exp.mpr hs₂)
  rw [Real.rpow_natCast,neg_one_mul,Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)] at h₁
  have hB' := hB.trans (le_self_pow₀ ha₁ (by decide : (2:ℕ) ≠ 0))
  have hr : 1 ≤ θ*Real.log A := by rw [mul_comm];exact (div_le_iff₀ hθ).mp hlog'
  have hcount : (s.grid.k:ℝ)+1 ≤ Real.exp (2*A) := by
    have hq : (s.grid.k:ℝ) ≤ q.setup.loss.K*A := s.grid.count
    refine le_trans (b:=A^12) ?_ (h₁.trans (Real.exp_le_exp.mpr (by linarith only [ha])))
    refine le_trans (b:=A^2) ?_ (pow_le_pow_right₀ ha₁ (by decide))
    linarith only [ha₁,hq,mul_le_mul_of_nonneg_right hK ha.le]
  have ht := fun k => (hbig k).1
  have hu₁ := fun k (_ : k ≤ j+1) => (hbig k).2 _ (s.flat_shot b.grid k).bound
  have hread (i : ℕ) (hi : i ≤ j) (t : UnitTorus) :=
    b.terminal_reading_bound (o:=0) (hlow i) (by simpa only [pow_zero,one_mul] using hobs i hi)
      hH₀ hD (hacc s) h₄ (hs _ (hlast _ (hi.trans hj.le))) t

  obtain ⟨l,hl,hlend,hrel,hρ⟩ := b.turn_last_face19 hj (hθ'.trans (by norm_num)) hr
  have hafter : A^o*s.grid.t 0 < s.grid.t (l+1) := by
    have hh := b.turn_half hlend (Nat.le_succ j)
    apply lt_of_not_ge
    intro hle
    rw [← (show s.grid.t 0 = s.startTime from s.grid.start)] at hafter₀
    have h₀ : A^(o+2)*s.grid.t 0 ≤ 2*(A^o*s.grid.t 0) :=
      hafter₀.trans (hh.trans (mul_le_mul_of_nonneg_left hle (by norm_num)))
    rw [pow_add,mul_comm (A^o),mul_assoc] at h₀
    exact (not_lt.mpr h₀) (mul_lt_mul_of_pos_right (by nlinarith only [hA] : 2 < A^2)
      (mul_pos (pow_pos ha _) (s.grid.pos 0)))
  rw [Real.rpow_natCast] at hsmall
  have hsub : 28 ≤ A := by linarith only [hA]
  have hleg₀ := fun k => hleg h (s.flat_shot b.grid k).bound
    (s.flat_shot b.grid k).arc (plate_slender q.beta ha hπ (b.grid.interval _).2)
  have he := hsurvey.tail.trans (Real.exp_le_exp.mpr (by unfold c; linarith only [ha] :
    -256*((frozenExponent q m.H K+60+11)*A) ≤ -256*((c+65)*A)))
  have hcomp : ∀ z, z ∉ E → Cloud.CompactPast s.grid (fun r => h.frozenMask r z)
      (s.grid.firstFace (b.grid.atTime (j+1))) n o A :=
    fun z hz i hi => hsurvey.compact z hz i (hi.trans (hlast _ hj))
  have hpoly (k : ℕ) (hk : k ≤ j+1) : h.TerminalPolynomial
      (h.contact (s.flat_shot b.grid k).bound (s.flat_shot b.grid k).arc)
      (s.grid.firstFace (b.grid.atTime k)) (c+16) := by
    rw [show c+16 = frozenExponent q m.H K by unfold c; ring]
    exact henergy k (hk.trans hj)
  have hsample := hsamp b hw hd' hj hl hlend hH hv₀ hobs hhigh ht (hs'.trans
      (Real.exp_le_exp.mpr (by linarith only [ha])))
  have hprev := b.turn_stage hd hj hl hlend hsmall hafter hsub hD hβ hw hθ'
    (by linarith only [hlog]) hn ho hB' hφ hm hdep hH hc hgate hr
    (fun i hi => hp _ (Nat.le_of_lt_succ hi)) hread ht hobs hv₀ h₂ hcount (hacc s) h₁ h₃ h₄
    (fun k _ => b.plate_time hlog k) hγ hL hγ' hL' (fun k _ => hleg₀ k)
    (fun k hk => hu₁ k (Nat.le_succ_of_le hk)) hs' hsurvey.measurable he hcomp
    (fun k hk => hpoly k (Nat.le_succ_of_le hk)) (fun k hk => hsample k (Nat.le_succ_of_le hk))
  let μ := (ν₀).restrict (h.safe (s.grid.firstFace (b.grid.atTime (j+1))))
  have hrep (k : ℕ) (h₀ : j ≤ k) (hk : k ≤ j+1) (p : Ends) :
      GreenPieces W μ (sensorRadius s l)
        (fun z => Reading.report (h.contact (s.flat_shot b.grid k).bound (s.flat_shot b.grid k).arc).positive
          (b.earlierMark (j+1) X v a (s.flat_shot b.grid k) z) p)
        (A^D*G) (Real.exp ((frozenExponent q m.H K+1)*A)*G) ((A^36)⁻¹*G) := by
    rw [show frozenExponent q m.H K+1 = c+17 by unfold c;ring]
    refine turn_convert (H:=H) (c:=c) (U:=turnTotal A θ o (turnSites n)) (a:=a)
      Measure.restrict_le_self ?_ ha'
      (zero_le_one.trans (turnTotal_base ha _ _ _)) hG hAG
      hprice.1 hprice.2.1 hprice.2.2.1 hprice.2.2.2
    rcases le_or_gt (dist p.1 p.2) (A^2*b.grid.scale k) with hn₀ | hf
    · have hrel' : s.grid.t (l+1) ≤ A^46 * b.grid.scale k^2 := by
        refine hrel.trans (mul_le_mul (le_self_pow₀ ha₁ (by decide)) ?_ (sq_nonneg _)
          (by positivity))
        exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (b.grid.ordered h₀)) _
      exact b.turn_next hd hj hl hlend hsmall hafter hsub hβ hw hθ' (by linarith only [hlog])
        hn ho hB' hφ hm hdep hH hc hgate hr (fun i hi => hp _ (Nat.le_of_lt_succ hi))
        hread ht (hacc s) h₄ hγ hL hγ' hL' (hleg₀ k) (hu₁ k hk) hs' hsurvey.measurable he
        hcomp (hpoly k hk) (hsample k hk) hprev hk hrel' hn₀
    have hlim : 9*(256*(A^2/32769*Real.exp (b.grid.atTime k))) ≤ 1 := by
      have hx := Real.exp_le_exp.mpr (b.grid.interval k).2
      refine le_trans (b:=A^5*Real.exp (-β*A)) ?_ hsmall
      rw [←mul_assoc (256:ℝ),←mul_assoc 9]
      exact mul_le_mul (by linarith only [sq_nonneg A,pow_le_pow_right₀ ha₁ (show 2 ≤ 5 by decide)])
        hx (Real.exp_pos _).le (by positivity)
    have hsp := hscene₀ h (s.flat_shot b.grid k).bound (s.flat_shot b.grid k).arc
      (hready s) hlim
    rw [show c+6+3=c+9 by ring] at hcost
    exact b.turn_opposite hβ hA hc hH hf (ht (j+1)) hv₀ h₂ hcount (hacc s) h₄
      (b.plate_time hlog k) hs' hk hsp hcost
  refine ⟨sensorRadius s l,hρ,?_⟩
  intro p
  refine ⟨hrep j le_rfl (Nat.le_succ _) p,?_⟩
  have heq : b.terminalEntry (j+1) X p =
      (fun z => Reading.report (b.front (j+1)).positive
        (b.earlierMark (j+1) X v a (s.flat_shot b.grid (j+1)) z) p) := by
    funext z
    exact congrArg (fun T => Reading.report (b.front (j+1)).positive T p)
      (b.full_row (j+1) X (s.flat_shot b.grid (j+1)) z)
  rw [heq]
  exact hrep (j+1) (Nat.le_succ _) le_rfl p

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
