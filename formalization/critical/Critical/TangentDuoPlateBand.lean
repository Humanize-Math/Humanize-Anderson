import Critical.TangentDuoPanelUse
import Critical.TangentDuoPlateDelta
import Critical.TangentDuoPlatePaid
import Critical.TangentDuoPlateMean

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance plateBandFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance plateBandSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance plateBandBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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

def cutRadius (o : ℕ) := 46+o+2+3

def travelCost (A : ℝ) (o n : ℕ) :=
  A^(ticket o n) + (2*Real.exp (A^(1/2:ℝ))*(3*A^(4*cutRadius o+19)) + 1)

def Promoted (j k l i n o : ℕ) (X : Column) (v : Input) (a H c R : ℝ) (E : Set (ℕ → Ω)) :=
  ∀ x : UnitTorus, ∃ Y : (ℕ → Ω) → ℝ,
    PlatePaid W (sensorRadius s l) A c (H/a) R Y ∧ ∀ᵐ z ∂ν₀,
      z ∈ h.safe ((level) (j+1)) → z ∉ E →
      Cloud.CompactPast s.grid (fun r => h.frozenMask r z) ((level) (j+1)) n o A →
      h.FrozenVacant z x (300*(A^2*rad k)) (s.grid.t (i+1)/8) i ((level) k) →
        ∀ p : Ends, dist p.1 x ≤ A^2*rad k → dist p.2 x ≤ A^2*rad k →
          ‖Reading.report (h.contact (s.flat_shot b.grid k).bound (s.flat_shot b.grid k).arc).positive
            (b.earlierMark k X v a (s.flat_shot b.grid k) z) p‖ ≤ a*‖Y z‖

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem distant_time (hj : j < b.grid.part.count) (hl : l ∈ b.faces j)
    (hk : k ≤ j) (hi : b.Distant k l o i)
    (hrel : s.grid.t (l+1) ≤ A^46 * rad k^2)
    (hθ : θ ≤ 1) (hA : 1 ≤ Real.log A) :
    (k₀) < k ∧ j ≤ k + layers θ (46+o) ∧
      (time₁) ≤ b.grid.atTime (k₀) + (46+o+2:ℕ)*Real.log A := by
  have he := (b.terminal_levels hk).trans (Finset.mem_Ico.mp hl).1
  have ht := hi.2.1.trans_le he
  have hb : (k₀) < k := by
    by_contra! hle
    exact (not_le.mpr hi.2.1) ((b.terminal_levels hle).trans_eq (b.recorded_level hl ht hi.1))
  have hm : s.grid.t (l+1) ≤ A^(46+o)*s.grid.t (i+1) := by
    rw [pow_add,mul_assoc]
    exact hrel.trans (mul_le_mul_of_nonneg_left hi.2.2.2.2 (pow_nonneg s.pos.le _))
  have hlag := b.panel_index_lag hj hl ht hm
  exact ⟨hb,by omega, (rk).arc.2.trans ((s.grid.logPoint_mono
    (Nat.succ_le_succ he)).trans (b.panel_index_span hj hl ht hm hθ hA))⟩

private theorem slot_walk_bound {G : ℝ}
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

theorem plate_promotion (hd : DecisionJets W φ m B)
    (hs : b.Sampled j k l i n o X (vr) (pay) H c)
    (hH : 0 ≤ H) (hA : 16 ≤ A) (hc : 0 ≤ c)
    (hi : (k₀) ≤ k) (hk : (before) ≤ (end₁))
    (hr : 1 ≤ θ*Real.log A)
    (hgate : Price A (cutRadius o+1) 60)
    (hp : ∀ j < k, 1/(4*A) ≤ |(s.flat_shot b.grid j).denominator h|)
    (hread : ∀ j < k, ∀ t, Bound ((ν₀).restrict (h.safe ((level) j)))
      128 (b.terminalReading j X t) (A^13*H))
    (hbig : ∀ j, b.PanelWide j X (vr) (pay) (Real.exp A*(pay)) c)
    (hγ : 0 < γ) (hL : 0 < L)
    (hγ' : c+51 ≤ γ*A) (hL' : 3*L^2 ≤ Real.exp A)
    (hg : b.TerminalRadii k (k₀) (before) (cutRadius o)
      (pulseRadius s (before) (h.contact (rk).bound (rk).arc).S + (tube)))
    (hleg : let a := h.contact (rk).bound (rk).arc
          ∀ z x, TerminalLeg a z (normalPulse a) x A L γ)
    (hU : ∀ z, ‖h.jointRate (π₁) (before) z‖ ≤ Real.exp (c*A))
    (he : ∀ᵐ z ∂(ν₀).restrict (h.safe (before)), z ∉ E → ∀ p : Ends,
      let a := h.contact (rk).bound (rk).arc
      ‖h.heatLine a (before) z (normalPulse a) p‖ ≤ Real.exp (A^(1/2:ℝ))/a.S^3)
    {r : ℝ} (hu : A^13 ≤ r)
    (hprev : ∀ i < k, ∀ e : Ix × Ix, e.1.1.1.val = i →
        sensorRadius s l < ((pairs₀) (j+1)).radius e.1 →
        ∀ x, PlatePaid W (sensorRadius s l) A c (H/(pay)) r (b.panelSlot X i x)) :
    b.Promoted j k l i n o X (vr) (pay) H c (travelCost A o n*r) E := by
  have ha := s.pos
  have hf := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hA₁ : 1 ≤ A := by linarith
  have h₁ := (one_le_pow₀ hA₁).trans hu
  have hg₀ : 0 ≤ H/(pay) := by positivity
  have h₁₀ := zero_le_one.trans h₁
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast ((Nat.one_le_floor_iff A).mpr hA₁)
  intro x
  have hv := b.plate_basket k X (k₀) x (ρ:=sensorRadius s l)
    hgate hr hp hg₀ h₁ hc (by
      intro g hgj t
      have hh := b.slot_walk_bound hgj.2 t (hread g hgj.2 t)
      rw [mul_div_assoc] at hh
      exact hh.mono (mul_le_mul_of_nonneg_right hu hg₀)) (by
      intro t e hₑ _ h₅
      have hu₁ := (FlatTape.pair_before b.grid b.ready h k e (Finset.mem_filter.mp hₑ).1).1
      exact hprev _ hu₁ e rfl h₅ _)
  obtain ⟨Z,hZ,hz⟩ := b.whole_delta hd (vr) hi (rk) hn hg hA hγ hL hγ' hL' hleg hU
    (hbig _) (hbig _) he x
  have herr : Real.exp (-((c+50)*A))*Real.exp ((c+3)*A) ≤ Real.exp (-30*A) := by
    rw [←Real.exp_add,Real.exp_le_exp]; linarith only [hA]
  have hQ := hv.spend hZ hg₀ (by positivity : 0 ≤ 2*Real.exp (A^(1/2:ℝ))) (Real.exp_pos _).le herr
  obtain ⟨Y,hY,hy⟩ := hs x
  have hu₁ : 1 ≤ A^(ticket o n) := one_le_pow₀ hA₁
  have hY₀ : PlatePaid W (sensorRadius s l) A c (H/(pay)) (A^(ticket o n)) Y := by
    refine hY.mono (le_of_eq (mul_div_assoc _ _ _)) (le_mul_of_one_le_left (Real.exp_pos _).le hu₁)
      (by positivity) ?_
    exact (Real.exp_le_exp.mpr (by linarith only [hA] : -33*A ≤ -30*A)).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le hu₁)
  have hsum := hY₀.join hQ (by positivity) (by positivity)
  have hsum' := hsum.mono hg₀ (v:=travelCost A o n*r) (by
    unfold travelCost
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
def plateFactor (A : ℝ) (o n : ℕ) :=
  A^12*((2*(n:ℝ)+1)*travelCost A o n + 2) + 1

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem lost_union (hA : 16 ≤ A)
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

theorem plate_collect (hA : 16 ≤ A) (hD : |D₀| ≤ A)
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
    (hopt : ∀ z : ℕ → Ω, Cloud.CompactPast s.grid (fun r => h.frozenMask r z)
        (end₁) n o A →
      ∀ x : UnitTorus, ∃ d : Fin (2*n+1),
        h.FrozenVacant z x (300*(tube)) (s.grid.t (pick d+1)/8) (pick d) (before))
    (hprom : ∀ d, b.Promoted j k l (pick d) n o X (vr) (pay) H c (travelCost A o n*r) F)
    (x : UnitTorus) :
    PlatePaid W (sensorRadius s l) A c (H/(pay)) (plateFactor A o n*r) (b.panelSlot X k x) := by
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
  have tr : 0 ≤ travelCost A o n := by unfold travelCost; positivity
  have rr := zero_le_one.trans hr
  choose Y hY hy using (fun d => hprom d x)
  have hy₀ := PlatePaid.sum Finset.univ Y (fun d _ => hY d)
  rw [Finset.card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at hy₀
  have h₁ := (hy₀.join h₀ (by positivity) (by norm_num)).dilate (pow_nonneg ha.le 12)
  have hs₀ := (h.safe_meas (s.flat_shot b.grid (j+1)).bound).compl
  have hf' := hf.trans (Real.exp_le_exp.mpr (by
    linarith only [ha,mul_le_mul_of_nonneg_right hc ha.le] :
    -256*(2*(c+16)*A) ≤ -256*((c+65)*A)))
  refine (PlatePaid.mono (u:=A^12*((2*(n:ℝ)+1)*(travelCost A o n*r) + 2)+1)
    (v:=plateFactor A o n*r) (g:=g) ?_ hg (by
      unfold plateFactor
      linarith only [hr,le_mul_of_one_le_right (pow_nonneg ha.le 12) hr]))
  refine h₁.ignore hg ha.le ((hs₀.union hE).union hF) (lost_union hA hs he hf') (hcurrent x) ?_
  filter_upwards [ae_all_iff.mpr hy] with z hz hz'
  have hsz : z ∈ (S₁) := by by_contra ht; exact hz' (Or.inl (Or.inl ht))
  have hv := hcomp z (fun he => hz' (Or.inl (Or.inr he)))
  obtain ⟨d,hclear⟩ := hopt z hv x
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


private def SlowPrice (f : ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ A in atTop, |f A| ≤ Real.exp (ε*A)

private theorem slow_const (c : ℝ) : SlowPrice (fun _ => c) := by
  intro ε he
  filter_upwards [eventually_ge_atTop (|c| / ε)] with A ha
  have hc := (div_le_iff₀ he).mp ha
  linarith only [hc,Real.add_one_le_exp (ε*A)]

private theorem slow_nat (n : ℕ) : SlowPrice (fun A => A^n) := by
  intro ε he
  filter_upwards [(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑n) ε he).eventually
    (ge_mem_nhds (show (0:ℝ) < 1 by norm_num)),eventually_gt_atTop (0:ℝ)] with A ha hA
  rw [Real.rpow_natCast,neg_mul,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),
    one_mul] at ha
  rw [abs_of_nonneg (pow_nonneg hA.le n)]
  exact ha

private theorem slow_half : SlowPrice (fun A => Real.exp (A^(1/2:ℝ))) := by
  intro ε he
  filter_upwards [eventually_ge_atTop ((1/ε)^2),eventually_gt_atTop (0:ℝ)] with A ha hA
  rw [abs_of_pos (Real.exp_pos _),Real.exp_le_exp,←Real.sqrt_eq_rpow]
  refine (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  rw [div_pow,one_pow,div_le_iff₀ (by positivity)] at ha
  have ht := mul_le_mul_of_nonneg_right ha hA.le
  rw [mul_pow]
  nlinarith only [ht]

private theorem slow_mul {f g : ℝ → ℝ} (hf : SlowPrice f) (hg : SlowPrice g) :
    SlowPrice (fun A => f A*g A) := by
  intro ε he
  filter_upwards [hf (ε/2) (by positivity),hg (ε/2) (by positivity)] with A ha hb
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) (Real.exp_pos _).le).trans_eq (by
    rw [←Real.exp_add]; congr 1; ring)

private theorem slow_add {f g : ℝ → ℝ} (hf : SlowPrice f) (hg : SlowPrice g) :
    SlowPrice (fun A => f A+g A) := by
  intro ε he
  filter_upwards [hf (ε/2) (by positivity),hg (ε/2) (by positivity),
    slow_const 2 (ε/2) (by positivity)] with A ha hb hc
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2)] at hc
  refine (abs_add_le _ _).trans ((add_le_add ha hb).trans ?_)
  rw [←two_mul]
  exact (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans_eq (by
    rw [←Real.exp_add]; congr 1; ring)

private theorem slow_pow {f : ℝ → ℝ} (hf : SlowPrice f) (n : ℕ) :
    SlowPrice (fun A => (f A)^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact slow_const 1
  | succ n ih => simp only [pow_succ]; exact slow_mul ih hf

theorem plate_prices (o n d : ℕ) {χ : ℝ} (hχ : 0 < χ) :
    ∀ᶠ A : ℝ in atTop, (plateFactor A o n)^(d+1)*A^13 ≤ Real.exp (offsetGain χ/2*A) := by
  have h₀ : SlowPrice (fun A => travelCost A o n) :=
    slow_add (slow_nat (ticket o n))
      (slow_add (slow_mul (slow_mul (slow_const 2) slow_half)
        (slow_mul (slow_const 3) (slow_nat (4*cutRadius o + 19)))) (slow_const 1))
  have h₁ : SlowPrice (fun A => plateFactor A o n) :=
    slow_add (slow_mul (slow_nat 12)
      (slow_add (slow_mul (slow_const (2*(n:ℝ)+1)) h₀) (slow_const 2))) (slow_const 1)
  have h₂ := slow_mul (slow_pow h₁ (d+1)) (slow_nat 13)
  filter_upwards [h₂ (offsetGain χ/2) (half_pos (offset_pos hχ))] with A ha
  exact (le_abs_self _).trans ha

theorem plate_iteration (hA : 1 ≤ A) (hH : 0 ≤ H) (hu : c+234 ≤ u₀)
    (hprice : (plateFactor A o n)^(layers θ (46+o)+1)*A^13 ≤ Real.exp (offsetGain χ/2*A))
    (hstep : ∀ k ≤ j, ∀ e : Ix × Ix, e.1.1.1.val = k →
      sensorRadius s l < ((pairs₀) (j+1)).radius e.1 →
      j ≤ k+layers θ (46+o) ∧
        ∀ {r : ℝ}, A^13 ≤ r →
          (∀ i < k, ∀ f : Ix × Ix, f.1.1.1.val = i →
            sensorRadius s l < ((pairs₀) (j+1)).radius f.1 →
            ∀ x, PlatePaid W (sensorRadius s l) A c (H/(pay)) r (b.panelSlot X i x)) →
          ∀ x, PlatePaid W (sensorRadius s l) A c (H/(pay)) (plateFactor A o n*r)
            (b.panelSlot X k x)) :
    b.LargeSlots j l X H χ u₀ := by
  have ha := s.pos
  have hpay := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hg : 0 ≤ H/(pay) := by positivity
  let L := layers θ (46+o)
  let δ := j-L
  let T := plateFactor A o n
  have ht : 1 ≤ T := by
    unfold T plateFactor
    exact le_add_of_nonneg_left (by unfold travelCost; positivity)
  have grow (i k : ℕ) (hik : i ≤ k) :
      T^i*A^13 ≤ T^k*A^13 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht hik) (pow_nonneg ha.le _)
  have top (k : ℕ) (hk : k ≤ j) :
      ∀ e : Ix × Ix, e.1.1.1.val = k →
      sensorRadius s l < ((pairs₀) (j+1)).radius e.1 →
      ∀ x, PlatePaid W (sensorRadius s l) A c (H/(pay)) (T^(k+1-δ)*A^13)
        (b.panelSlot X k x) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro e he hv x
      obtain ⟨hl,hs⟩ := hstep k hk e he hv
      have hδ : δ ≤ k := Nat.sub_le_iff_le_add.mpr hl
      rw [show k+1-δ = k-δ+1 by omega,pow_succ',mul_assoc]
      exact hs (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ht))
        (fun i hi f hf hw y => (ih i hi (hi.le.trans hk) f hf hw y).mono hg
          (grow _ _ (Nat.sub_le_sub_right hi δ))) x
  intro k hk e _ he hv x
  have hd : k+1-δ ≤ L+1 := by unfold δ; omega
  have hi := top k hk e he hv x
  have hc := hi.mono hg ((grow _ _ hd).trans hprice)
  have hχ : offsetGain χ ≤ 1/4 := offset_le χ
  have he₀ : Real.exp (offsetGain χ/2*A)*Real.exp (-30*A) ≤ Real.exp (-16*A) := by
    rw [←Real.exp_add,Real.exp_le_exp]
    linarith only [ha,mul_le_mul_of_nonneg_right hχ ha.le]
  exact Allowance.mono hc (le_of_eq (mul_div_assoc _ _ _).symm) (by
    rw [←Real.exp_add,Real.exp_le_exp]
    linarith only [ha,mul_le_mul_of_nonneg_right hχ ha.le,mul_le_mul_of_nonneg_right hu ha.le])
      he₀ he₀


/-- Simultaneous control of all cells in the aperture. The reading on the
chosen earlier interval and the additional noise have the same location,
so the resulting majorant still uses one sample on the given ball. -/
theorem plate_stage (hd : DecisionJets W φ m B)
    (hj : j < b.grid.part.count) (hl : l ∈ b.faces j)
    (hafter : A^o*s.grid.t 0 < s.grid.t (l+1))
    (hA : 28 ≤ A) (hD : |D₀| ≤ A)
    (hβ : β ≤ 1/100000000) (hw : A ≤ -w.1)
    (hθ : θ ≤ 1/5000000000) (hθ₁ : 512 ≤ A^θ) (hg : 20 ≤ Real.log A)
    (hn : 0 < n) (ho : (span)+46 ≤ o)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 4*φ.radius ≤ A) (hm : 2*m.d.φ.radius ≤ A) (hdep : m.dependency ≤ A)
    (hH : (pay) ≤ H) (hc : 45 ≤ c) (hu : c+234 ≤ u₀)
    (hprice : (plateFactor A o n)^(layers θ (46+o)+1)*A^13 ≤ Real.exp (offsetGain χ/2*A))
    (hgate : Price A (cutRadius o+1) 60) (hr : 1 ≤ θ*Real.log A)
    (hp : ∀ i < j+1, 1/(4*A) ≤ |(s.flat_shot b.grid i).denominator h|)
    (hread : ∀ i ≤ j, ∀ t, Bound ((ν₀).restrict (h.safe ((level) i)))
      128 (b.terminalReading i X t) (A^13*H))
    (hbig : ∀ i, b.PanelWide i X (vr) (pay) (Real.exp A*(pay)) c)
    (hobs : ∀ k ≤ j, b.observedDepth k X (s.flat_shot b.grid k) ≤ H)
    (hv : ‖(vr)‖ ≤ Real.exp (8*A)*(pay))
    (h₁ : 4/β^2 ≤ Real.exp A)
    (hcount : (s.grid.k:ℝ)+1 ≤ Real.exp (2*A)) (hacc : s.Account (Real.exp (2*A)))
    (h₃ : A^12 ≤ Real.exp A) (h₄ : Reading.report_bound.choose ≤ Real.exp A)
    (h₅ : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (h₆ : ∀ k ≤ j, 1/(h.contact (s.flat_shot b.grid k).bound (s.flat_shot b.grid k).arc).S
      ≤ Real.exp (3*A))
    (hγ : 0 < γ) (hL : 0 < L)
    (hγ' : c+51 ≤ γ*A) (hL' : 3*L^2 ≤ Real.exp A)
    (hleg : ∀ k ≤ j, let a := h.contact (s.flat_shot b.grid k).bound (s.flat_shot b.grid k).arc
          ∀ z x, TerminalLeg a z (normalPulse a) x A L γ)
    (hU : ∀ k ≤ j, ∀ z, ‖h.jointRate (π₁) ((level) k) z‖ ≤ Real.exp (c*A))
    (hs : (ν₀).real (S₁)ᶜ ≤ Real.exp (-256*((c+65)*A)))
    (hE : MeasurableSet E) (he : (ν₀).real E ≤ Real.exp (-256*((c+65)*A)))
    (hcomp : ∀ z, z ∉ E → Cloud.CompactPast s.grid (fun r => h.frozenMask r z) (end₁) n o A)
    (henergy : ∀ k ≤ j, ∃ F, MeasurableSet F ∧ (ν₀).real F ≤ Real.exp (-256*(2*(c+16)*A)) ∧
      ∀ᵐ z ∂(ν₀).restrict (h.safe ((level) k)), z ∉ F → ∀ p : Ends,
        let a := h.contact (s.flat_shot b.grid k).bound (s.flat_shot b.grid k).arc
        ‖h.heatLine a ((level) k) z (normalPulse a) p‖ ≤ Real.exp (A^(1/2:ℝ))/a.S^3)
    (hsamp : ∀ k ≤ j, ∀ i, b.Distant k l o i → b.Sampled j k l i n o X (vr) (pay) H c) :
    b.LargeSlots j l X H χ u₀ := by
  have ha := s.pos
  have h₀ : 16 ≤ A := by linarith only [hA]
  have h₂ : 0 ≤ c := by linarith only [hc]
  have hpay := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hH₀ := hpay.le.trans hH
  have hθ' : θ ≤ 1 := by linarith only [hθ]
  have hg' : 1 ≤ Real.log A := by linarith only [hg]
  refine b.plate_iteration (by linarith only [hA]) hH₀ hu hprice ?_
  intro k hk e hₑ hρ
  have hrel := b.large_radius h₀ hD hₑ hρ
  obtain ⟨pick,hdist,hopt⟩ :=
    b.plate_options hβ hj hl hk hθ hθ₁ hg h₀ hn ho hB hD hₑ hρ hafter
  have hcut := fun d => b.distant_time hj hl hk (hdist d) hrel hθ' hg'
  refine ⟨(hcut 0).2.1,?_⟩
  intro r hr' hprev x
  have hr₀ := (one_le_pow₀ (by linarith only [hA] : 1 ≤ A)).trans hr'
  have hface := b.terminal_levels (hk.trans (Nat.le_succ j))
  have hs₀ : (ν₀).real (h.safe ((level) k))ᶜ ≤ Real.exp (-256*((c+64)*A)) :=
    (measureReal_mono (Set.compl_subset_compl.mpr (Shot.later_safe h hface))).trans
      (hs.trans (Real.exp_le_exp.mpr (by linarith only [ha] : -256*((c+65)*A) ≤ -256*((c+64)*A))))
  have hh := b.plate_mean (hbig k) hH (hobs k hk) hs₀ h₂ hacc h₅
  have hcap := b.plate_caps (hbig k) (by linarith only [hc]) hD hv h₀ h₁ hcount hacc (h₆ k hk) h₃ h₄
  obtain ⟨F,hF,hfee,hsource⟩ := henergy k hk
  refine b.plate_collect h₀ hD hH₀ hc hr₀ hs hE he hcomp hF hfee hh hcap pick hopt ?_ x
  intro d
  have hprev' := b.whole_radii (i:=b.panelIndex j (pick d)) (k:=k)
    hw (s.flat_shot b.grid k).bound (s.flat_shot b.grid k).arc hφ hm hdep hA (hcut d).2.2
  exact b.plate_promotion hd (hsamp k hk _ (hdist d)) hH₀ h₀ h₂
    (hcut d).1.le hface hr hgate (fun i hi => hp _ (hi.trans_le (hk.trans (Nat.le_succ _))))
    (fun i hi => hread i (hi.le.trans hk)) hbig hγ hL hγ' hL' hprev'
    (hleg k hk) (hU k hk) hsource hr' hprev

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

