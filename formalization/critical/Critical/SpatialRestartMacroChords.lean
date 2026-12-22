import Critical.TangentDuoHeatLine
import Critical.AnnulusFrozenSubtract
import Critical.SpatialRestartMacroRows
import Critical.TangentThermalFreshCover
import Critical.TangentSlotPulseShot

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroChordsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance macroChordsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroChordsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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

variable {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ] {κ Y : ℝ}
local notation "Z₀" => (ℕ → Ω)

section
local notation "η₁" => (1/100000000 : ℝ)

local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h

theorem repeated_term (hi : i ≤ k) (X : Column) (t : UnitTorus) (p : (Ix) × (Ix))
    (hp : p ∈ ((pairs₀) i).active) :
    (b.terminalMotion i X).perturb.term t p =ᵐ[ν₀]
      (b.terminalMotion k X).perturb.term t p := by
  let L := h.channels (last)
  let Y := FlatTape.sampleRows b.grid (b.terminalWalk X i)
  let Y' := FlatTape.sampleRows b.grid (b.terminalWalk X k)
  have he : Y.G p.1 t = Y'.G p.1 t := by
    have hu := (FlatTape.pair_before b.grid b.ready h i _ hp).1
    change (b.terminalWalk X i p.1.1.1).read (place p.1 t) =
      (b.terminalWalk X k p.1.1.1).read (place p.1 t)
    rw [b.terminal_kept X hu,b.terminal_kept X (hu.trans_le hi)]
  exact Raw.Readings.equal_term W (Y.readings W L) (((pairs₀) i).stencil (last))
    (Y'.readings W L) (((pairs₀) k).stencil (last)) t p p rfl rfl rfl rfl
    (congrArg (Raw.Scan.rebuild W L).average he)

theorem prefix_raw (hi : i ≤ k) (X : Column) (t : UnitTorus) :
    ∀ᵐ z ∂ν₀, (b.terminalMotion k X).perturb.raw t z -
      (b.terminalMotion i X).perturb.raw t z =
      ∑ p ∈ b.batch k i, (b.terminalMotion k X).perturb.term t p z := by
  let F := (b.terminalMotion k X).perturb
  let S := ((pairs₀) k).active
  have he : ((pairs₀) i).active = S.filter (fun p => (p.1.1.1:ℕ) < i) := by
    ext p
    unfold S FlatTape.pairSet earlier
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨⟨h.1,h.2.trans_le hi⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  filter_upwards [(ae_ball_iff ((pairs₀) i).active.countable_toSet).mpr
    (b.repeated_term hi X t)] with z hz
  have hu : (b.terminalMotion i X).perturb.raw t z =
      ∑ p ∈ S.filter (fun p => (p.1.1.1:ℕ) < i), F.term t p z := by
    rw [←he]
    exact Finset.sum_congr rfl fun p hp => hz p hp
  rw [hu,sub_eq_iff_eq_add']
  have hb := Finset.sum_filter_add_sum_filter_not S (fun p => (p.1.1.1:ℕ) < i)
    (fun p => F.term t p z)
  simp only [not_lt] at hb
  exact hb.symm

theorem term_moment (k : ℕ) (X : Column) {p : (Ix) × (Ix)}
    (hp : p ∈ ((pairs₀) k).active) (n : ℕ) :
    MemLp (fun q : (ℕ → Ω) × UnitTorus => (b.terminalMotion k X).perturb.term q.2 p q.1)
      n ((ν₀).prod volume) := by
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) :=
    ⟨by rw [torusVolume4]; norm_num⟩
  exact term_lp W (b.terminalMotion k X).measures (((pairs₀) k).stencil (last)) p hp n

theorem term_integrable (k : ℕ) (X : Column) :
    ∀ᵐ z ∂ν₀, ∀ p ∈ ((pairs₀) k).active,
      Integrable (fun t => (b.terminalMotion k X).perturb.term t p z) volume := by
  refine (ae_ball_iff ((pairs₀) k).active.countable_toSet).mpr (fun p hp => ?_)
  have hu := b.term_moment k X hp 1
  rw [Nat.cast_one,memLp_one_iff_integrable] at hu
  exact hu.prod_right_ae

theorem prefix_average (hi : i ≤ k) (X : Column) :
    ∀ᵐ z ∂ν₀, (b.terminalMotion k X).perturb.average volume z -
      (b.terminalMotion i X).perturb.average volume z =
      ∫ t, ∑ p ∈ b.batch k i, (b.terminalMotion k X).perturb.term t p z := by
  letI : MeasurableSpace (D₁) := borel _
  letI : BorelSpace (D₁) := ⟨rfl⟩
  let F := (b.terminalMotion k X).perturb
  let G := (b.terminalMotion i X).perturb
  let V (p) (q : (ℕ → Ω) × UnitTorus) := F.term q.2 p q.1
  have hm (p) : StronglyMeasurable (V p) :=
    measured_term W (b.terminalMotion k X).measures (((pairs₀) k).stencil (last)) p
  have hh : ∀ᵐ z ∂ν₀, ∀ᵐ t ∂(volume : Measure UnitTorus),
      F.raw t z - G.raw t z = ∑ p ∈ b.batch k i, V p (z,t) := by
    have hu := (b.terminalMotion k X).measures.measured_raw W (((pairs₀) k).stencil (last))
    have hv := (b.terminalMotion i X).measures.measured_raw W
      (((pairs₀) i).stencil (last))
    have hs := Finset.stronglyMeasurable_sum (b.batch k i) (fun p _ => hm p)
    exact (Measure.ae_ae_comm (p:=fun z t =>
      F.raw t z - G.raw t z = ∑ p ∈ b.batch k i, V p (z,t)) (measurableSet_eq_fun
        (hu.sub hv).measurable hs.measurable)).mpr (.of_forall (b.prefix_raw hi X))
  filter_upwards [hh,b.term_integrable k X,b.term_integrable i X] with z hz hF hG
  have hi₀ : Integrable (fun t => F.raw t z) volume :=
    integrable_finset_sum ((pairs₀) k).active hF
  have hj₀ : Integrable (fun t => G.raw t z) volume :=
    integrable_finset_sum ((pairs₀) i).active hG
  exact (integral_sub hi₀ hj₀).symm.trans (integral_congr_ae hz)


theorem hits_integrable (k : ℕ) (X : Column) (D : ℕ) (x : UnitTorus) :
    ∀ᵐ z ∂ν₀, ∀ i, Integrable (fun t => ∑ p ∈ b.batch k i,
      b.hits D x t p * ‖(b.terminalMotion k X).perturb.term t p z‖) volume := by
  filter_upwards [b.term_integrable k X] with z hz
  intro i
  refine integrable_finset_sum _ (fun p h => ?_)
  have hu := hz p (Finset.mem_filter.mp h).1
  exact hu.norm.bdd_mul (b.hits_meas D x p).aestronglyMeasurable
    ⟨1,fun t => b.hits_size D x t p⟩


def heatSlice (k : ℕ) (X : Column) (i D : ℕ)
    (x : UnitTorus) (z : ℕ → Ω) : D₁ :=
  ∫ t, ∑ e ∈ b.batch k i,
    b.hits D x t e • ((b.terminalMotion k X).perturb.term t e z)

theorem slice_bound (k : ℕ) (X : Column) (i D : ℕ)
    (x : UnitTorus) :
    ∀ᵐ z ∂ν₀, ‖b.heatSlice k X i D x z‖ ≤ b.hitSum k X i D x z := by
  filter_upwards [b.hits_integrable k X D x] with z hz
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (.of_forall fun _ => norm_nonneg _) (hz i) (.of_forall fun t => ?_))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ b.hits D x t e by unfold hits;split <;> norm_num)]

theorem slice_integrable (k : ℕ) (X : Column) (i D : ℕ)
    (x : UnitTorus) :
    ∀ᵐ z ∂ν₀, Integrable (fun t => ∑ e ∈ b.batch k i,
      b.hits D x t e • ((b.terminalMotion k X).perturb.term t e z)) volume := by
  filter_upwards [b.term_integrable k X] with z hz
  refine integrable_finset_sum _ (fun p h => ?_)
  have hu := hz p (Finset.mem_filter.mp h).1
  refine hu.norm.mono' ((b.hits_meas D x p).aestronglyMeasurable.smul hu.aestronglyMeasurable)
    (.of_forall fun t => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (b.hits_size _ _ _ _)

def heatRemainder (k i : ℕ) (X : Column) (D : ℕ)
    (x : UnitTorus) (z : ℕ → Ω) : D₁ :=
  (b.terminalMotion k X).perturb.average volume z -
    (b.terminalMotion i X).perturb.average volume z - b.heatSlice k X i D x z

theorem heat_remainder (hi : i ≤ k) (X : Column) (D : ℕ)
    (x : UnitTorus) :
    ∀ᵐ z ∂ν₀, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (T : D₁ →L[ℝ] V),
      (∀ e ∈ b.batch k i, ∀ᵐ t ∂(volume : Measure UnitTorus), b.hits D x t e = 0 →
        T ((b.terminalMotion k X).perturb.term t e z) = 0) →
      T (b.heatRemainder k i X D x z) = 0 := by
  classical
  filter_upwards [b.prefix_average hi X,b.term_integrable k X,b.slice_integrable k X i D x]
    with z he hf hg
  intro V _ _ _ T hT
  let F := (b.terminalMotion k X).perturb
  have hu : Integrable (fun t => ∑ e ∈ b.batch k i, F.term t e z) volume :=
    integrable_finset_sum _ (fun e h => hf e (Finset.mem_filter.mp h).1)
  have he' : ∀ᵐ t ∂(volume : Measure UnitTorus), ∀ e ∈ b.batch k i,
      b.hits D x t e = 0 → T (F.term t e z) = 0 :=
    (ae_ball_iff (b.batch k i).countable_toSet).mpr hT
  rw [heatRemainder,he,heatSlice,map_sub,←T.integral_comp_comm hu,←T.integral_comp_comm hg,sub_eq_zero]
  refine integral_congr_ae (he'.mono fun t ht => ?_)
  dsimp only
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun e hv => ?_
  by_cases h : b.hits D x t e = 0
  · rw [h,zero_smul,map_zero]
    exact ht e hv h
  have h₁ : b.hits D x t e = 1 := by
    unfold hits at h ⊢
    split
    · rfl
    · rename_i hn
      exact False.elim (h (if_neg hn))
  rw [h₁,one_smul]

end

section
local notation "η₁" => (1/100000000 : ℝ)
variable {D : ℕ}
local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spot_closed (h : s.Room w) (x : UnitTorus) (l : ℕ) (R : ℝ) :
    IsClosed {u : D₁ | ∀ r ≤ l, ∀ y, dist y x ≤ R → h.bareSpot (π₁) r u y = 0} := by
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun r => isClosed_iInter fun _ =>
    isClosed_iInter fun y => isClosed_iInter fun _ => ?_
  let c := h.channels r (Fin.last r)
  let T := c.lift.comp ((π₁) r)
  exact isClosed_eq ((continuous_eval_const y).comp
    (c.signal.subtypeL.continuous.comp T.continuous)) continuous_const

structure TerminalRadii (k i l D : ℕ) (R : ℝ) : Prop where
  grid : Tangent.Radii.window A D₀ + 2*(annulus A θ:ℝ)+1 ≤ A^D/2/2
  width : ∀ r ≤ l, ∀ a : Fin b.grid.part.count, r ≤ (level) a →
    let c := h.channels r (Fin.last r)
    c.ε*c.φ.radius ≤ A^D/2/2/b.grid.cells a
  span : ∀ a : Fin b.grid.part.count, i ≤ (a:ℕ) → (a:ℕ)<k →
    R ≤ A^D/2/b.grid.cells a

theorem heat_miss_raw  (X : Column)
    (hg : b.TerminalRadii k i l D R) (x t : UnitTorus) {p : (Ix) × (Ix)}
    (hp : p ∈ b.batch k i) (hmiss : b.hits D x t p = 0) :
    ∀ᵐ z ∂ν₀, ∀ r ≤ l, ∀ y, dist y x ≤ R →
      h.bareSpot (π₁) r ((b.terminalMotion k X).perturb.term t p z) y = 0 := by
  let V := (b.terminalMotion k X).perturb
  let B := ((pairs₀) k).stencil (last)
  let Y := (b.terminalMotion k X).measures
  obtain ⟨hp',hi⟩ := Finset.mem_filter.mp hp
  have he : A^D/b.grid.cells p.1.1.1 ≤ dist x (place p.1 t) := by
    by_contra! h
    simp only [FlatBoard.hits,if_pos h,one_ne_zero] at hmiss
  filter_upwards [(Y.realize W B).identity p.1 t] with z hz
  intro r hb y hy
  let c := h.channels r (Fin.last r)
  have hm : p ∉ Lattice.hits (b.grid.cells) (annulus A θ) y t (A^D/2) := by
    intro hu
    have hu' := (Finset.mem_filter.mp hu).2
    have h₁ := dist_triangle x y (place p.1 t)
    rw [dist_comm x y] at h₁
    have hr := (he.trans h₁).trans_lt (add_lt_add_of_le_of_lt (hy.trans (hg.span p.1.1.1 hi (FlatTape.pair_before b.grid b.ready h k _ hp').1)) hu')
    rw [← add_div,add_halves] at hr
    exact (lt_irrefl _ hr)
  obtain ⟨hf,hu⟩ := Lattice.far («level»:=fun a => (level) a)
    b.ready (last) r c y t hg.grid (hg.width r hb) p (Finset.mem_filter.mp hp').1 hm
  let g : c.signal →ₗ[ℝ] ℝ :=
    {toFun := fun u => u.val y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl}
  let T := c.lift.comp ((π₁) r)
  have hh : g (T (V.h t p.2)) = 0 := hf
  have hv : g (T (V.primitive t p.1 z)) = 0 := by
    change g (T ((Y.realize W B).U p.1 t z)) = 0
    rw [hz]
    exact hu _
  change g (T (V.term t p z)) = 0
  simp only [Motion.term,map_smul,map_sub,hh,hv,smul_zero,sub_zero]

theorem heat_miss  (X : Column)
    (hg : b.TerminalRadii k i l D R) (x : UnitTorus) {p : (Ix) × (Ix)}
    (hp : p ∈ b.batch k i) :
    ∀ᵐ z ∂ν₀, ∀ᵐ t ∂(volume : Measure UnitTorus), b.hits D x t p = 0 →
      ∀ r ≤ l, ∀ y, dist y x ≤ R →
      h.bareSpot (π₁) r ((b.terminalMotion k X).perturb.term t p z) y = 0 := by
  letI : MeasurableSpace (D₁) := borel _
  letI : BorelSpace (D₁) := ⟨rfl⟩
  let V := (b.terminalMotion k X).perturb
  let T (a : (ℕ → Ω) × UnitTorus) := V.term a.2 p a.1
  let U := {u : D₁ | ∀ r ≤ l, ∀ y, dist y x ≤ R →
    h.bareSpot (π₁) r u y = 0}
  have hh : Measurable T :=
    (Even.Pieces.measured_term W (b.terminalMotion k X).measures
      (((pairs₀) k).stencil (last)) p).measurable
  have hm : MeasurableSet {a : (ℕ → Ω) × UnitTorus |
      b.hits D x a.2 p = 0 → T a ∈ U} := by
    simp only [imp_iff_not_or]
    exact (measurableSet_eq_fun ((b.hits_meas D x p).comp measurable_snd)
      measurable_const).compl.union ((spot_closed h x l R).measurableSet.preimage hh)
  refine (Measure.ae_ae_comm (p:=fun z t => b.hits D x t p = 0 → T (z,t) ∈ U) hm).mpr ?_
  filter_upwards with t
  by_cases he : b.hits D x t p = 0
  · exact (b.heat_miss_raw X hg x t hp he).mono fun _ hz _ => hz
  · exact .of_forall fun _ h => (he h).elim


theorem spot_remainder  (X : Column) (hi : i ≤ k)
    (hg : b.TerminalRadii k i l D R) (x : UnitTorus) :
    ∀ᵐ z ∂ν₀, ∀ r ≤ l, ∀ y, dist y x ≤ R →
      h.bareSpot (π₁) r (b.heatRemainder k i X D x z) y = 0 := by
  have ht := (ae_ball_iff (b.batch k i).countable_toSet).mpr
    (fun p hp => b.heat_miss X hg x hp)
  filter_upwards [b.heat_remainder hi X D x,ht] with z hz ht'
  intro r hb y hy
  let c := h.channels r (Fin.last r)
  let T := c.signal.subtypeL.comp (c.lift.comp ((π₁) r))
  let V : D₁ →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ y).comp T
  exact hz V fun p hp => (ht' p hp).mono fun _ hv he => hv he r hb y hy

end

section
local notation "η₁" => (1/100000000 : ℝ)
theorem shifted_support {D : ℕ} {S : ℝ} (hS : s.grid.t l ≤ S) (X : Column) (hi : i ≤ k)
    (hl : l ≤ s.grid.k) (hn : 1 ≤ (⌊A⌋₊:ℝ)) (p : Ends)
    (hg : b.TerminalRadii k i l D (pulseRadius s l S)) :
    ∀ᵐ z ∂ν₀, h.frozenGood l z → ∀ f g : Dᵣ,
      Screen.Supported f (testing (A^2*Real.sqrt S) p.1) →
      Screen.Supported g (testing (A^2*Real.sqrt S) p.2) →
      ⟪(f:H₀),h.frozenNoise (π₁) l z (b.heatRemainder k i X D p.2 z) (g:H₀)⟫_ℂ = 0 := by
  have hr : Real.sqrt (s.grid.t l) ≤ A^2*Real.sqrt S :=
    (Real.sqrt_le_sqrt hS).trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ (hn.trans (Nat.floor_le s.pos.le))))
  filter_upwards [b.spot_remainder X hi hg p.2, h.muted_noise (π₁) hl hn,
    h.telescope_noise (π₁) hl] with z hz ht ht'
  intro hs f g hf hh
  let u := b.heatRemainder k i X D p.2 z
  exact silent_cross hl hr (ht hs u p.2 _ hz) _ (fun j => h.incidence (π₁) j z u)
    (ht' hs u l le_rfl) hf hh



def terminalDelta (i k : ℕ) (X : Column) (l : ℕ) (z : ℕ → Ω) : Op :=
  ((Shot.factor A (r₀) w.2.1.2.1 X:ℝ):ℂ) •
    ((b.terminalMotion i X).response l z - (b.terminalMotion k X).response l z)

theorem split_response (i k : ℕ) (X : Column)
    (l D : ℕ) (x : UnitTorus) (z : ℕ → Ω) :
    let U := h.jointRate (π₁) l z
    let σ := Shot.factor A (r₀) w.2.1.2.1 X
    b.terminalDelta i k X l z + (σ:ℂ) • U (b.heatSlice k X i D x z) =
      -(σ:ℂ) • U (b.heatRemainder k i X D x z) := by
  intro U σ
  let V := (b.terminalMotion k X).perturb.average volume z
  let F := (b.terminalMotion i X).perturb.average volume z
  change (σ:ℂ) • (U F - U V) + _ =
    -(σ:ℂ) • U (V-F-b.heatSlice k X i D x z)
  rw [map_sub,map_sub,neg_smul,smul_sub,smul_sub,smul_sub]
  abel


def TerminalLeg (a : Contact (ℕ → Ω) β) (z : ℕ → Ω)
    (F : UnitTorus → UnitTorusL2) (x : UnitTorus) (A D γ : ℝ) :=
  let v := a.G z (F x)
  ‖v‖ ≤ D/a.S ∧ ∃ u : UnitTorusDomain, Screen.Supported u (testing (A^2*Real.sqrt a.S) x) ∧
    ‖v - (u:H₀)‖ ≤ D/a.S * Real.exp (-(γ*A^2))

theorem terminal_silent {D : ℕ} (F : UnitTorus → UnitTorusL2) (X : Column) (hi : i ≤ k)
    (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l) (hn : 1 ≤ (⌊A⌋₊:ℝ))
    (p : Ends) (hg : b.TerminalRadii k i l D (pulseRadius s l (h.contact hl ht).S))
    (hγ : 0 < γ) (hL₀ : 0 < L) (hp : ∀ z x, TerminalLeg (h.contact hl ht) z F x A L γ) :
    ∀ᵐ z ∂ν₀, h.frozenGood l z →
      h.frozenNoise (π₁) l z = h.jointRate (π₁) l z →
      let a := h.contact hl ht
      let V := b.terminalDelta i k X l
      let U := h.jointRate (π₁) l z
      let H := Shot.factor A (r₀) w.2.1.2.1 X*b.hitSum k X i D p.2 z
      ‖⟪a.G z (F p.1),V z (a.G z (F p.2))⟫_ℂ‖ ≤ ‖h.heatLine a l z F p‖*H +
        3*(L/a.S)*((L/a.S)*Real.exp (-(γ*A^2)))*(‖V z‖+‖U‖*H) := by
  filter_upwards [b.shifted_support (l:=l) (s.grid.onArc hl ht).before X hi hl hn p hg, b.slice_bound k X i D p.2] with z hz he
  intro hs hm a V U H
  let σ := Shot.factor A (r₀) w.2.1.2.1 X
  have hσ : 0 ≤ σ := (Shot.factor_pos _ _ _ _).le
  let e := b.heatSlice k X i D p.2 z
  obtain ⟨hb₁,f,hf,hf'⟩ := hp z p.1
  obtain ⟨hb₂,g,hg,hg'⟩ := hp z p.2
  have hx : ⟪(f:H₀),(V z+(σ:ℂ) • U e) (g:H₀)⟫_ℂ = 0 := by
    have hu : ⟪(f:H₀),h.jointRate (π₁) l z (b.heatRemainder k i X D p.2 z)
        (g:H₀)⟫_ℂ = 0 := by
      rw [←hm]
      exact hz hs f g hf hg
    unfold V σ U e
    rw [b.split_response]
    rw [ContinuousLinearMap.smul_apply,inner_smul_right,hu,mul_zero]
  have hS := a.positive
  have hL : (L/a.S)*Real.exp (-(γ*A^2)) ≤ (L/a.S) :=
    mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hb := silent_total_fee (L:=(L/a.S)) (E:=(L/a.S)*Real.exp (-(γ*A^2)))
    (by positivity) (by positivity) hL hb₁ hb₂ hf' hg' σ (V z) (U e) hσ hx
  refine hb.trans (add_le_add ?_ ?_)
  · change σ*‖h.heatLine a l z F p e‖ ≤ _
    exact (mul_le_mul_of_nonneg_left (((h.heatLine a l z F p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left he (norm_nonneg _))) hσ).trans_eq
        (by unfold H σ;ring)
  have he' : σ*‖U e‖ ≤ ‖U‖*H :=
    (mul_le_mul_of_nonneg_left ((U.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left he (norm_nonneg _))) hσ).trans_eq
      (by unfold H σ;ring)
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl ‖V z‖) he')
    (show 0 ≤ 3*(L/a.S)*((L/a.S)*Real.exp (-(γ*A^2))) by positivity))

end


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
