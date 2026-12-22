import Critical.TangentDuoPanelOpening
import Critical.TangentDuoTurnChain
import Critical.TangentSlotNearOrder
import Critical.TangentSlotNearWalk
import Critical.TangentSlotNearWidth

noncomputable section
namespace Critical.Tangent.Cylindrical.Local
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance turnAverageFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 450000


open Metric



open Channel
variable {n : ℕ}





namespace Lattice

variable {K L : ℕ} {A R : ℝ} {m : Fin K → ℕ}

open scoped Classical
variable {K L j : ℕ} {A R : ℝ} {m : Fin K → ℕ} {level : Fin K → ℕ}
    {r : ℝ} {den : Fin K → ℝ} {hd : ∀ i, Real.exp (-(4*A)) ≤ |den i|}
    {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    [StandardBorelSpace Ω] [Nonempty Ω]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {a : Fin (n+1) → Channel}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

local instance turnAverageSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance turnAverageBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
set_option synthInstance.maxHeartbeats 120000

open Critical.Shield.Method.Vary.Gauge (earlier)
variable (cut : ℕ)

theorem panel_linear_average (h : Prepared m L A R)
    (b : Raw.Scan Ω UnitTorus (Tag m L) A) {c : Fin j → Channel} (a : Fin (n+1) → Channel)
    (hr : 0 < r) (ha : R+2*L+1 ≤ r/2)
    (hw : ∀ i u, (i:Fin j).val ≤ level u → (c i).ε*(c i).φ.radius ≤ r/2/m u)
    {k : ℕ} (hk : k ≠ 0) {M D : ℝ} (hm : 0 ≤ M) (hD : 0 ≤ D)
    (hb : ∀ (i : Tag m L) t, i.1.1.val < cut → Even.Bound ν₀ (2*k) (b.G i t) M)
    (hc : ∀ i : Fin K, i.val < cut → |mass L / den i| ≤ D)
    {ρ : Measure UnitTorus} [IsProbabilityMeasure ρ] (hA : 1 ≤ A) :
    let d := (earlier (h.pairs level den hd) (fun u => u.1.1.val) cut).stencil n
    let V := (b.readings W a).motion W d
    Even.Bound ν₀ (2*k) (fun z => push n c (V.average ρ z))
      ((volumePrice K L r * ‖push n c‖) *
        (Real.exp (8*A/(2*k)) * (D * ((M+M)+Even.linearPair k*(M+M))))) := by
  let d := (earlier (h.pairs level den hd) (fun u => u.1.1.val) cut).stencil n
  let v := b.readings W a
  let V := v.motion W d
  let C := D * ((M+M)+Even.linearPair k*(M+M))
  have hnn : 0 ≤ Even.linearPair k := zero_le_one.trans (Even.linearPair_one k)
  have hc' : 0 ≤ C := by unfold C; positivity
  have hp := mul_ne_zero (by decide : (2:ℕ) ≠ 0) hk
  let F (z : (ℕ → Ω) × UnitTorus) := push n c (V.raw z.2 z.1)
  have hF : StronglyMeasurable F :=
    (push n c).continuous.comp_stronglyMeasurable (v.measured_raw W d)
  have hcost : 0 ≤ volumePrice K L r * ‖push n c‖ :=
    mul_nonneg (volumePrice_nn _ _ _) (norm_nonneg (push n c))
  have hs : (d.active.card:ℝ) ≤ Real.exp (8*A/(2*k))^(2*k) := by
    refine d.count.trans_eq ?_
    rw [←Real.exp_nat_mul,Nat.cast_mul,Nat.cast_two,mul_div_cancel₀ _ (by positivity)]
  have he (t : UnitTorus) (p : Tag m L × Tag m L) (hx : p ∈ d.active) :
      Even.Bound ν₀ (2*k) (V.term t p) C := by
    have hcut : p.1.1.1.val < cut := (Finset.mem_filter.mp hx).2
    obtain ⟨e,hr,hi,_⟩ := v.single W d t p hx
    let u := -d.weight p.1 p.2/d.denom p.1
    have hu : ‖u‖ ≤ D := by
      rw [Real.norm_eq_abs,show u = -(d.weight p.1 p.2/d.denom p.1) from neg_div _ _,abs_neg]
      exact hc p.1.1.1 hcut
    have hw' := b.conditional_even W a d p.1 t hp (hb _ _ hcut)
    exact (Even.linear_pair hk e hr hi hw' (d.unit t p hx) u).mono
      (mul_le_mul_of_nonneg_right hu (by positivity))
  have hu : Even.Bound ((ν₀).prod ρ) (2*k) F
      ((volumePrice K L r * ‖push n c‖) * (Real.exp (8*A/(2*k)) * C)) := by
    refine Even.Bound.sections hp (by positivity) hF.aestronglyMeasurable ?_
    intro t
    exact Even.Bound.envelope hp d.active hc' hcost (Real.exp_pos _).le hs (he t)
      (hF.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (panel_norm (level:=level) (den:=den) (hd:=hd) W cut h v hr ha hw t)
  obtain ⟨q,_⟩ := v.pack W d (ρ:=ρ) hA
  have hw' : (fun z => ∫ t, F (z,t) ∂ρ) =ᵐ[ν₀] (fun z => push n c (V.average ρ z)) := by
    filter_upwards [(q.aggregate.integrable (by norm_num)).prod_right_ae] with z hz
    exact (push n c).integral_comp_comm hz
  have hi := hu.avg hp
  exact ⟨hi.pos,hi.measured.congr hw',(eLpNorm_congr_ae hw'.symm).le.trans hi.upper⟩

end Lattice
end Critical.Tangent.Cylindrical.Local
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance turnWalkFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable [StandardBorelSpace Ω] [Nonempty Ω]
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
local instance turnWalkSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance turnWalkBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}



open Tangent.Match
variable {E : Set (ℕ → Ω)} {D χ u₀ : ℝ} {n o : ℕ}

variable {p' b₀ r : ℕ}
local notation "σ₀" => Shot.factor A (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X
local notation "τ" => s.startTime

theorem panel_linear_motion (hw : A ≤ -w.1) (hφ : 4*φ.radius ≤ A)
    (hm : 2*m.d.φ.radius ≤ A) (ht : 1 ≤ θ*Real.log A)
    (hb : ∀ i < k, 1/(4*A) ≤ |(s.flat_shot b.grid i).denominator h|)
    (hl : l ≤ s.grid.k) (hs : ‖push (last) (h.channels l)‖ ≤ A/s.startTime)
    (hp : p' ≠ 0) (hD : 0 ≤ D)
    (hq : ∀ i < k, ∀ t, Even.Bound ν₀ (2*p') ((b.terminalWalk X k i).read t) (D/(σ₀))) :
    Even.Capped ν₀ (2*p') (b.terminalValue k X (b.terminalWalk X k) l)
      (prefixRate m l * ((A^17 * (A/s.startTime)) *
        (Real.exp (8*A/(2*p')) * (4*A*((D+D)+Even.linearPair p'*(D+D)))))) := by
  let V := b.terminalMotion k X
  have ha := s.pos
  have hu : 0 < σ₀ := Shot.factor_pos A (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X
  have hr : 0 ≤ Even.linearPair p' := zero_le_one.trans (Even.linearPair_one p')
  have hv := b.panel_volume ht
  let den (i : Fin (endIndex)) := (s.flat_shot b.grid i).denominator h
  let Y := FlatTape.sampleRows b.grid (b.terminalWalk X k)
  let a := h.channels (last)
  let c := h.channels l
  have h₁ : ∀ i, Real.exp (-(4*A)) ≤ |den i| :=
    fun i => (s.flat_shot b.grid i).denominator_lower h
  have h₂ : ∀ i : Fin (endIndex), i.val < k → |Lattice.mass (annulus A θ) / den i| ≤ 4*A := by
    intro i hi
    have hx : (1:ℝ) ≤ annulus A θ := by exact_mod_cast b.ready.annulus
    have hy : Lattice.mass (annulus A θ) ≤ 1 := inv_le_one_of_one_le₀
      (one_le_pow₀ (by linarith only [hx] : 1 ≤ (2:ℝ)*annulus A θ))
    rw [abs_div,abs_of_nonneg (by unfold Lattice.mass; positivity : 0 ≤ Lattice.mass (annulus A θ))]
    exact (div_le_div₀ zero_le_one hy (by positivity) (hb i hi)).trans (by
      field_simp)
  have he := panel_linear_average W k (ρ:=(V.offset:Measure UnitTorus)) (n:=last)
    («level»:=fun i => s.grid.firstFace (b.grid.atTime i)) (den:=den) (hd:=h₁) (c:=c)
    b.ready Y a (sq_pos_of_pos ha) b.terminal_window (b.terminal_channel hw hφ hm hl) hp
    (div_nonneg hD hu.le) (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) ha.le)
    (fun i t hi => hq i.1.1 hi (place i t)) h₂ (by linarith only [s.large])
  have hg := prefixRate_nn m l
  refine (he.capped.weighted (mul_nonneg hu.le hg) ?_).mono ?_
  · filter_upwards [h.prefix_cost (coord ((last)+1)) hl] with z hz
    change ‖σ₀ • V.response l z‖ ≤ _
    refine (_root_.norm_smul_le (σ₀) (V.response l z)).trans ?_
    rw [Real.norm_of_nonneg hu.le,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hz _) hu.le
  let f := Real.exp (8*A/(2*p')) * (4*A*((D+D)+Even.linearPair p'*(D+D)))
  have hf : 0 ≤ f := by unfold f; positivity
  have hd := s.startTime_pos
  refine le_trans (b:=prefixRate m l * ((volumePrice (endIndex) (annulus A θ) (A^2) *
    ‖push (last) c‖)*f)) (le_of_eq ?_) ?_
  · change σ₀ * prefixRate m l * ((volumePrice (endIndex) (annulus A θ) (A^2) * ‖push (last) c‖) *
      (Real.exp (8*A/(2*p')) * (4*A * ((D/σ₀+D/σ₀)+Even.linearPair p'*(D/σ₀+D/σ₀))))) = _
    unfold f
    field_simp
    ring
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul hv hs (norm_nonneg (push (last) c)) (by positivity)) hf) hg


theorem panel_linear_walk (hw : A ≤ -w.1) (hφ : 4*φ.radius ≤ A)
    (hm : 2*m.d.φ.radius ≤ A) (hθ : 1 ≤ θ*Real.log A)
    (hb : ∀ i < j+1, 1/(4*A) ≤ |(s.flat_shot b.grid i).denominator h|)
    (hu : ∀ l ≤ s.grid.k, ‖push (last) (h.channels l)‖ ≤ A/s.startTime)
    (hs : ∀ i ≤ j, (ν₀).real (h.safe ((level) i))ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hg : ‖w.2.1.2.1‖ ≤ 1) (hK : RateProbes s K)
    (hp : 128 ≤ 2*p') (hy : Even.Bound ν₀ (2*p') h.width (A^5/τ))
    (hD : shortSize s (forward (r₀) w.2.1.2.1 X) ≤ D)
    (he : 4*basisCharge*‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (24*A)*D)
    (hr : ∀ i ≤ j, (1+allGain m K)^((level) i) ≤ A^r)
    (hS : ∀ i ≤ j, (b.corner i).S ≤ A^o*τ)
    (htr : ∀ i ≤ j, prefixRate m ((level) i) ≤ A^b₀)
    (hk : k ≤ j+1)
    (hl : l ≤ s.grid.k) (hL : prefixRate m l ≤ A^b₀) :
    Even.Capped ν₀ (2*p') (b.terminalValue k X (b.terminalWalk X k) l)
      (((1+linearTransfer s D₀ A p' o b₀)^(k+1)*(A^(r+5)*D))/τ) := by
  have hA := s.pos
  have hτ := s.startTime_pos
  have hd := (shortSize_nn s _).trans hD
  let T := linearTransfer s D₀ A p' o b₀
  have ht := linearTransfer_nn s D₀ A p' o b₀
  have ht' : 1 ≤ 1+T := le_add_of_nonneg_right ht
  have ht₀ := zero_lt_one.trans_le ht'
  have hv := rowPrice_nn s D₀ A o
  induction k using Nat.strong_induction_on generalizing l with
  | h k ih =>
    let L := (1+T)^k*(A^(r+5)*D)
    have hℓ : 0 ≤ L := by unfold L; positivity
    have hu' : A^(r+5)*D ≤ L := le_mul_of_one_le_left (by positivity) (one_le_pow₀ ht')
    have hq : ∀ i < k, ∀ t, Even.Bound ν₀ (2*p') ((b.terminalWalk X k i).read t)
        (rowPrice s D₀ A o*L/σ₀) := by
      intro i hi x
      have hi' : i ≤ j := Nat.le_of_lt_succ (hi.trans_le hk)
      refine b.panel_reading hi (hs i hi') hg hK hp hy hD he (hr i hi')
        (hS _ hi') hu' ?_ x
      have hf := (s.flat_shot b.grid i).bound
      refine (ih i hi (hi.le.trans hk) hf (htr i hi')).mono ?_
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ ht' hi) (by positivity)) hτ.le
    have hx := b.panel_linear_motion hw hφ hm hθ
      (fun i hi => hb i (hi.trans_le hk)) hl (hu l hl) (by omega : p' ≠ 0) (mul_nonneg hv hℓ) hq
    refine hx.mono ?_
    have hnn := Even.linearPair_one p'
    refine (mul_le_mul_of_nonneg_right hL (by positivity)).trans ?_
    refine le_trans (b:=T*L/τ) (le_of_eq ?_) ?_
    · unfold T linearTransfer
      ring
    rw [pow_succ',mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) hℓ) hτ.le


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
