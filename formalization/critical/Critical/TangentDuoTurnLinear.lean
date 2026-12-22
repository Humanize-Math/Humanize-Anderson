import Critical.TangentDuoPlateBand

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance plateTurnLinearFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def Room.TerminalPolynomial (h : s.Room w) (a : Contact (ℕ → Ω) β) (l : ℕ) (c : ℝ) : Prop :=
  ∃ F, MeasurableSet F ∧ (ν₀).real F ≤ Real.exp (-256*(2*(c*A))) ∧
    ∀ᵐ z ∂(ν₀).restrict (h.safe l), z ∉ F → ∀ p : UnitTorus × UnitTorus,
      ‖h.heatLine a l z (Shot.normalPulse a) p‖ ≤ A^3/a.S^3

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
local instance plateTurnLinearSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance plateTurnLinearBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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


section
private theorem turn_multiplier
    {S H Z T V U Y : ℝ} (hA : 16 ≤ A) (ha : 0 ≤ a)
    (hS : 0 < S) (hS' : S ≤ 1) (hU : U ≤ Real.exp (c*A)) (hV : V ≤ a*Y)
    (hH : 0 ≤ H) (hY : 0 ≤ Y) (hL : 0 < L)
    (hγ : c+51 ≤ γ*A) (hL' : 3*L^2 ≤ Real.exp A)
    (hZ : Z ≤ A^3/S^3)
    (ht : T ≤ Z*(a*H) + 3*(L/S)*((L/S)*Real.exp (-(γ*A^2)))*(V+U*(a*H))) :
    S^3*T ≤ a*(2*A^3*H + Real.exp (-((c+50)*A))*Y) := by
  let X := A^3
  have hA₁ : 0 < A := by linarith
  have h₀ : 0 ≤ 3*(L/S)*((L/S)*Real.exp (-(γ*A^2))) := by positivity
  have hu : 0 ≤ a*H := mul_nonneg ha hH
  have he : S*(3*L^2)*Real.exp (-(γ*A^2)) ≤ Real.exp (-((c+50)*A)) := by
    refine (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (by positivity) hS').trans hL') (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hγ hA₁.le]
  have hu' : Real.exp (-((c+50)*A))*Real.exp (c*A) ≤ X := by
    refine le_trans ?_ (one_le_pow₀ (n:=3) (by linarith only [hA] : 1 ≤ A))
    rw [←Real.exp_add,Real.exp_le_one_iff]
    linarith only [hA]
  refine (mul_le_mul_of_nonneg_left (ht.trans (add_le_add
    (mul_le_mul_of_nonneg_right hZ hu)
    (mul_le_mul_of_nonneg_left (add_le_add hV (mul_le_mul_of_nonneg_right hU hu)) h₀)))
    (pow_nonneg hS.le _)).trans ?_
  calc
    _ = X*(a*H) + S*(3*L^2)*Real.exp (-(γ*A^2))*(a*Y+Real.exp (c*A)*(a*H)) := by
      unfold X
      field_simp
      ring
    _ ≤ X*(a*H) + Real.exp (-((c+50)*A))*(a*Y+Real.exp (c*A)*(a*H)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right he (by positivity))
    _ ≤ _ := by
      change _ ≤ a*(2*X*H + _)
      linarith only [mul_le_mul_of_nonneg_right hu' hu]

local notation "factor₁" => Shot.factor A (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X

private theorem turn_operator (hA : 16 ≤ A) (hi : b.PanelWide i X v (factor₁) (Real.exp A*(factor₁)) c)
    (hk : b.PanelWide k X v (factor₁) (Real.exp A*(factor₁)) c)
    (hl : l ≤ s.grid.k) :
    ∃ Z : (ℕ → Ω) → ℝ, Bound ν₀ 128 Z (Real.exp ((c+3)*A)) ∧
      ∀ᵐ z ∂ν₀, ‖b.terminalDelta i k X l z‖ ≤ (factor₁)*Z z := by
  let a := (factor₁)
  have ha : 0 < a := Shot.factor_pos _ _ _ _
  have hx := (hk.2 l hl).sub (hi.2 l hl) (by decide)
  obtain ⟨Y,hY,hy⟩ := hx
  have hh : Bound ν₀ 128 (fun z => a⁻¹ • Y z) (Real.exp ((c+3)*A)) := by
    apply ((hY.limit (by decide : 128 ≤ (256:ℕ))).scale a⁻¹).mono
    rw [Real.norm_of_nonneg (inv_nonneg.mpr ha.le),inv_mul_le_iff₀ ha]
    have he : 4 ≤ Real.exp (2*A) := by linarith only [Real.add_one_le_exp (2*A),hA]
    refine le_trans (b:=4*(Real.exp (c*A)*(Real.exp A*a))) (le_of_eq (by unfold a; ring)) ?_
    refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ Real.exp (c*A)*(Real.exp A*a))).trans_eq ?_
    rw [mul_comm a];simp only [← mul_assoc,←Real.exp_add];ring_nf
  refine ⟨_,hh,?_⟩
  filter_upwards [hy] with z hz
  change _ ≤ a*(a⁻¹ • Y z)
  rw [smul_eq_mul,←mul_assoc,mul_inv_cancel₀ ha.ne',one_mul,←b.earlier_delta i k X v]
  exact hz

/-- Uniform displacement within a full cube. The charge at the center
dominates every pair of evaluation points. -/
theorem turn_delta
    (hd : DecisionJets W φ m B) (v : Input) (hi : i ≤ k)
    (r : s.Shot y) (hn : 1 ≤ (⌊A⌋₊:ℝ))
    {D : ℕ} (hg : b.TerminalRadii k i (head₁) D
      (pulseRadius s (head₁) (h.contact r.bound r.arc).S+A^2*Real.exp y))
    (hA : 16 ≤ A) (hγ : 0 < γ) (hL : 0 < L)
    (hγ' : c+51 ≤ γ*A) (hL' : 3*L^2 ≤ Real.exp A)
    (hp : let a := h.contact r.bound r.arc
          ∀ z x, TerminalLeg a z (normalPulse a) x A L γ)
    (hU : ∀ z, ‖h.jointRate (π₁) (head₁) z‖ ≤ Real.exp (c*A))
    (h₁ : b.PanelWide i X v (factor₁) (Real.exp A*(factor₁)) c)
    (h₂ : b.PanelWide k X v (factor₁) (Real.exp A*(factor₁)) c)
    {E : Set (ℕ → Ω)}
    (he : ∀ᵐ z ∂(ν₀).restrict (h.safe (head₁)), z ∉ E → ∀ p : Ends,
      let a := h.contact r.bound r.arc
      ‖h.heatLine a (head₁) z (normalPulse a) p‖ ≤ A^3/a.S^3)
    (x : UnitTorus) :
    ∃ Z : (ℕ → Ω) → ℝ, Bound ν₀ 128 Z (Real.exp ((c+3)*A)) ∧
    ∀ᵐ z ∂ν₀, z ∈ h.safe (head₁) → z ∉ E →
      ∀ p : Ends, dist p.2 x ≤ A^2*Real.exp y →
      let a := h.contact r.bound r.arc
      ‖Reading.report a.positive (b.earlierMark k X v (factor₁) r z) p -
        Reading.report a.positive (b.earlierMark i X v (factor₁) r z) p‖ ≤
      (factor₁)*(2*A^3*‖b.hitSum k X i D x z‖ + Real.exp (-((c+50)*A))*‖Z z‖) := by
  let a := h.contact r.bound r.arc
  have ha := a.positive
  have hf := Shot.factor_pos A (r₀) w.2.1.2.1 X
  obtain ⟨Z,hZ,hz⟩ := b.turn_operator hA h₁ h₂ r.bound
  obtain ⟨_,hs,hu⟩ := hd h r.bound
  refine ⟨Z,hZ,?_⟩
  filter_upwards [hz,b.whole_silent (normalPulse a) X hi r.bound r.arc hn x hg hγ hL hp,
    b.slice_bound k X i D x, (ae_restrict_iff' (h.safe_meas r.bound)).mp he]
    with z hq hb hy hfee
  intro hzs hze p hy'
  have hg' := hzs
  rw [←hs] at hg'
  have hsil := hb (h.frozenSafe_good hg') (hu _ z) p hy'
  have hm := (norm_nonneg _).trans hy
  have hdelta := b.terminal_report_delta i k X v r p z
  dsimp only at hdelta ⊢
  rw [Real.norm_of_nonneg hm,hdelta,norm_neg,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg ha.le 3)]
  exact turn_multiplier hA hf.le ha (h.observation_time r.bound r.arc) (hU z)
    (hq.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hf.le)) hm (norm_nonneg _)
    hL hγ' hL' (hfee hzs hze p) hsil

end

def turnTravel (A : ℝ) (o n : ℕ) :=
  A^(ticket o n) + (2*A^3*(3*A^(4*cutRadius o+19)) + 1)

def Forwarded (j step k l i n o : ℕ) (X : Column) (v : Input) (a H c R : ℝ) (E : Set (ℕ → Ω)) :=
  ∀ x : UnitTorus, ∃ Y : (ℕ → Ω) → ℝ,
    PlatePaid W (sensorRadius s l) A c (H/a) R Y ∧ ∀ᵐ z ∂ν₀,
      z ∈ h.safe ((level) (j+1)) → z ∉ E →
      Cloud.CompactPast s.grid (fun r => h.frozenMask r z) ((level) (j+1)) n o A →
      h.FrozenVacant z x (300*(A^2*rad k)) (s.grid.t (i+1)/8) i ((level) k) →
        ∀ p : Ends, dist p.1 x ≤ A^2*rad k → dist p.2 x ≤ A^2*rad k →
          ‖Reading.report (h.contact (s.flat_shot b.grid k).bound (s.flat_shot b.grid k).arc).positive
            (b.earlierMark step X v a (s.flat_shot b.grid k) z) p‖ ≤ a*‖Y z‖

private theorem turn_walk_cost {G : ℝ}
    (hk : i < k) (t : UnitTorus)
    (hu : Bound ((ν₀).restrict (h.safe ((level) i))) 128 (b.terminalReading i X t) G) :
    Bound ν₀ 128 ((b.terminalWalk X k i).read t) (G/(pay)) := by
  have ha := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hz := hu.indicator (h.safe_meas (s.flat_shot b.grid i).bound)
  have hm : Measurable ((b.terminalWalk X k i).read t) :=
    (b.terminalWalk X k i).measured.comp (measurable_const.prodMk measurable_id)
  refine (hz.weighted (by positivity : 0 ≤ (pay)⁻¹) hm.aestronglyMeasurable ?_).mono
    (le_of_eq (inv_mul_eq_div _ _))
  filter_upwards [b.terminal_row_formula X hk] with z hq
  rw [hq t,Real.norm_eq_abs]
  by_cases h' : z ∈ b.good
  · rw [indicator_of_mem h',indicator_of_mem (b.safe i h')]
    refine (Shot.trim_self _ _).trans ?_
    rw [abs_div,abs_of_pos (Shot.factor_pos _ _ _ _),inv_mul_eq_div,Real.norm_eq_abs]
  rw [indicator_of_not_mem h',abs_zero]
  positivity

theorem turn_promote {step : ℕ} (hd : DecisionJets W φ m B)
    (hs : b.Sampled j k l i n o X (vr) (pay) H c)
    (hH : 0 ≤ H) (hA : 16 ≤ A) (hc : 0 ≤ c)
    (hi : (k₀) ≤ step) (hk : (before) ≤ (end₁))
    (hr : 1 ≤ θ*Real.log A)
    (hgate : Price A (cutRadius o+1) 60)
    (hp : ∀ j < step, 1/(4*A) ≤ |(s.flat_shot b.grid j).denominator h|)
    (hread : ∀ j < step, ∀ t, Bound ((ν₀).restrict (h.safe ((level) j)))
      128 (b.terminalReading j X t) (A^13*H))
    (hbig : ∀ j, b.PanelWide j X (vr) (pay) (Real.exp A*(pay)) c)
    (hγ : 0 < γ) (hL : 0 < L)
    (hγ' : c+51 ≤ γ*A) (hL' : 3*L^2 ≤ Real.exp A)
    (hg : b.TerminalRadii step (k₀) (before) (cutRadius o)
      (pulseRadius s (before) (h.contact (rk).bound (rk).arc).S + (tube)))
    (hleg : let a := h.contact (rk).bound (rk).arc
          ∀ z x, TerminalLeg a z (normalPulse a) x A L γ)
    (hU : ∀ z, ‖h.jointRate (π₁) (before) z‖ ≤ Real.exp (c*A))
    (he : ∀ᵐ z ∂(ν₀).restrict (h.safe (before)), z ∉ E → ∀ p : Ends,
      let a := h.contact (rk).bound (rk).arc
      ‖h.heatLine a (before) z (normalPulse a) p‖ ≤ A^3/a.S^3)
    {r : ℝ} (hu : A^13 ≤ r)
    (hprev : ∀ i < step, ∀ e : Ix × Ix, e.1.1.1.val = i →
        sensorRadius s l < ((pairs₀) (j+1)).radius e.1 →
        ∀ x, PlatePaid W (sensorRadius s l) A c (H/(pay)) r (b.panelSlot X i x)) :
    b.Forwarded j step k l i n o X (vr) (pay) H c (turnTravel A o n*r) E := by
  have ha := s.pos
  have hf := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hA₁ : 1 ≤ A := by linarith
  have h₁ := (one_le_pow₀ hA₁).trans hu
  have hg₀ : 0 ≤ H/(pay) := by positivity
  have h₁₀ := zero_le_one.trans h₁
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast ((Nat.one_le_floor_iff A).mpr hA₁)
  intro x
  have hv := b.plate_basket step X (k₀) x (ρ:=sensorRadius s l)
    hgate hr hp hg₀ h₁ hc (by
      intro g hgj t
      have hh := b.turn_walk_cost hgj.2 t (hread g hgj.2 t)
      rw [mul_div_assoc] at hh
      exact hh.mono (mul_le_mul_of_nonneg_right hu hg₀)) (by
      intro t e hₑ _ h₅
      have hu₁ := (FlatTape.pair_before b.grid b.ready h step e (Finset.mem_filter.mp hₑ).1).1
      exact hprev _ hu₁ e rfl h₅ _)
  obtain ⟨Z,hZ,hz⟩ := b.turn_delta hd (vr) hi (rk) hn hg hA hγ hL hγ' hL' hleg hU
    (hbig _) (hbig _) he x
  have herr : Real.exp (-((c+50)*A))*Real.exp ((c+3)*A) ≤ Real.exp (-30*A) := by
    rw [←Real.exp_add,Real.exp_le_exp]; linarith only [hA]
  have hQ := hv.spend hZ hg₀ (by positivity : 0 ≤ 2*A^3) (Real.exp_pos _).le herr
  obtain ⟨Y,hY,hy⟩ := hs x
  have hu₁ : 1 ≤ A^(ticket o n) := one_le_pow₀ hA₁
  have hY₀ : PlatePaid W (sensorRadius s l) A c (H/(pay)) (A^(ticket o n)) Y := by
    refine hY.mono (le_of_eq (mul_div_assoc _ _ _)) (le_mul_of_one_le_left (Real.exp_pos _).le hu₁)
      (by positivity) ?_
    exact (Real.exp_le_exp.mpr (by linarith only [hA] : -33*A ≤ -30*A)).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le hu₁)
  have hsum := hY₀.join hQ (by positivity) (by positivity)
  have hsum' := hsum.mono hg₀ (v:=turnTravel A o n*r) (by
    unfold turnTravel
    linarith only [h₁,le_mul_of_one_le_right (pow_nonneg ha.le (ticket o n)) h₁])
  refine ⟨_,hsum',?_⟩
  filter_upwards [hy,hz] with z hy' hz'
  intro hzs hze hz'' hx p h₃ h₄
  have hleft := hy' hzs hz'' hx p h₃ h₄
  have hright := hz' (Shot.later_safe h hk hzs) hze p h₄
  refine (norm_le_norm_add_norm_sub' _ _).trans ((add_le_add hleft hright).trans ?_)
  rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),←mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_abs_self _)) hf.le

/-- Combined loss of the two measurements, the finite selection of
vacant intervals, and the centering. -/
def turnCost (A : ℝ) (o n : ℕ) :=
  A^12*((2*(n:ℝ)+1)*turnTravel A o n + 2) + 1

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem turn_union (hA : 16 ≤ A)
    {G E F : Set (ℕ → Ω)}
    (hG : (ν₀).real G ≤ Real.exp (-256*((c+65)*A)))
    (hE : (ν₀).real E ≤ Real.exp (-256*((c+65)*A)))
    (hF : (ν₀).real F ≤ Real.exp (-256*((c+65)*A))) :
    (ν₀).real (G ∪ E ∪ F) ≤ Real.exp (-256*((c+64)*A)) := by
  refine (measureReal_union_le _ _).trans ((add_le_add
    ((measureReal_union_le _ _).trans (add_le_add hG hE)) hF).trans ?_)
  have hu : 3 ≤ Real.exp (256*A) := by linarith only [Real.add_one_le_exp (256*A),hA]
  rw [show -256*((c+64)*A) = 256*A + -256*((c+65)*A) by ring,Real.exp_add]
  linarith only [mul_le_mul_of_nonneg_right hu (Real.exp_pos (-256*((c+65)*A))).le]

theorem turn_collect (hA : 16 ≤ A) (hD : |D₀| ≤ A)
    (hH : 0 ≤ H) (hc : 45 ≤ c) {r : ℝ} (hr : 1 ≤ r)
    (hs : (ν₀).real (S₁)ᶜ ≤ Real.exp (-256*((c+65)*A)))
    (hE : MeasurableSet E) (he : (ν₀).real E ≤ Real.exp (-256*((c+65)*A)))
    (hcomp : ∀ z, z ∉ E → Cloud.CompactPast s.grid (fun r => h.frozenMask r z) (end₁) n o A)
    {F : Set (ℕ → Ω)} (hF : MeasurableSet F)
    (hf : (ν₀).real F ≤ Real.exp (-256*(2*(c+16)*A)))
    (hmean : ∀ p : Ends, ‖Reading.report (h.contact (rk).bound (rk).arc).positive
      (∫ z, (sold) z ∂ν₀) p‖ ≤ (pay)*min (2*(H/(pay))) (Real.exp ((c+14)*A)))
    (hcurrent : ∀ x, Capped ν₀ 256 (b.panelSlot X k x) (Real.exp ((c+25)*A)))
    (pick : Fin (2*n+1) → ℕ)
    (hopt : ∀ z : ℕ → Ω, z ∉ E →
      ∀ x : UnitTorus, ∃ d : Fin (2*n+1),
        h.FrozenVacant z x (300*(tube)) (s.grid.t (pick d+1)/8) (pick d) (before))
    (hprom : ∀ d, b.Forwarded j k k l (pick d) n o X (vr) (pay) H c (turnTravel A o n*r) F)
    (x : UnitTorus) :
    PlatePaid W (sensorRadius s l) A c (H/(pay)) (turnCost A o n*r) (b.panelSlot X k x) := by
  have ha := s.pos
  have hd := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hg : 0 ≤ H/(pay) := by positivity
  let g := H/(pay)
  let M := min (2*g) (Real.exp ((c+14)*A))
  have hm : 0 ≤ M := le_min (mul_nonneg (by norm_num) hg) (Real.exp_pos _).le
  have h₀ : PlatePaid W (sensorRadius s l) A c g 2 (fun _ => M) :=
    PlatePaid.flat (by norm_num) hm (min_le_left _ _)
      ((min_le_right _ _).trans ((Real.exp_le_exp.mpr (by linarith only [ha] :
        (c+14)*A ≤ (c+16)*A)).trans (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num))))
  have tr : 0 ≤ turnTravel A o n := by unfold turnTravel; positivity
  have rr := zero_le_one.trans hr
  choose Y hY hy using (fun d => hprom d x)
  have hy₀ := PlatePaid.sum Finset.univ Y (fun d _ => hY d)
  rw [Finset.card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at hy₀
  have h₁ := (hy₀.join h₀ (by positivity) (by norm_num)).dilate (pow_nonneg ha.le 12)
  have hs₀ := (h.safe_meas (s.flat_shot b.grid (j+1)).bound).compl
  have hf' := hf.trans (Real.exp_le_exp.mpr (by
    linarith only [ha,mul_le_mul_of_nonneg_right hc ha.le] :
    -256*(2*(c+16)*A) ≤ -256*((c+65)*A)))
  refine (PlatePaid.mono (u:=A^12*((2*(n:ℝ)+1)*(turnTravel A o n*r) + 2)+1)
    (v:=turnCost A o n*r) (g:=g) ?_ hg (by
      unfold turnCost
      linarith only [hr,le_mul_of_one_le_right (pow_nonneg ha.le 12) hr]))
  refine h₁.ignore hg ha.le ((hs₀.union hE).union hF) (turn_union hA hs he hf') (hcurrent x) ?_
  filter_upwards [ae_all_iff.mpr hy] with z hz hz'
  have hsz : z ∈ (S₁) := by by_contra ht; exact hz' (Or.inl (Or.inl ht))
  have hv := hcomp z (fun he => hz' (Or.inl (Or.inr he)))
  obtain ⟨d,hclear⟩ := hopt z (fun he => hz' (Or.inl (Or.inr he))) x
  let C := (∑ i, ‖Y i z‖) + M
  have hC : 0 ≤ C := add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hm
  have hY₀ : 0 ≤ ∑ i, ‖Y i z‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [Real.norm_of_nonneg hY₀,Real.norm_of_nonneg hm,Real.norm_of_nonneg hC,
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg ha.le 12) hC)]
  refine b.plate_cost hA hD z x hC ?_
  intro p h₃ h₄
  have hpair := hz d hsz (fun h => hz' (Or.inr h)) hv hclear p h₃ h₄
  let G := fun U => Reading.report (h.contact (rk).bound (rk).arc).positive U p
  have hsub : G ((sold) z - ∫ b, (sold) b ∂ν₀) =
      G ((sold) z) - G (∫ b, (sold) b ∂ν₀) := by
    simp only [G,Reading.report,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
      inner_sub_right,mul_sub]
  change ‖G _‖ ≤ _
  rw [hsub]
  refine (norm_sub_le _ _).trans ((add_le_add hpair (hmean p)).trans ?_)
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (Finset.single_le_sum (f:=fun i => ‖Y i z‖) (fun i _ => norm_nonneg _) (Finset.mem_univ d))
    le_rfl) hd.le

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end
