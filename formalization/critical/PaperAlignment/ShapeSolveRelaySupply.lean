import PaperAlignment.ShapeSolveCertified
import PaperAlignment.ShapeSolveBallLong
import PaperAlignment.ShapeJumpScale
import PaperAlignment.ShapeJumpEarly
import PaperAlignment.ShapeSolveShift

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveRelayState : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1



variable {σ g H M R : ℝ} {X : Bloc}

open Tangent.Match.ShapeSolve Tangent.Radii
variable {τ c : ℝ} {board₀ : Sensor ν₀ N A τ}
local notation "rad" => Tangent.Radii.radius N A τ
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => F.grid.firstFace (rtime i))
local notation "history" => shapeRecords h (rad 0) X

open Cubic.Warm
open Board (Reachable ReadySwitch)
variable {C M' J R' : ℝ} (board : Board (F.pinned r₀) w N τ M)
local notation "stage" => (F.pinned r₀)
local notation "stageRoom" => board.room.self_of_nhds



variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] Room.dual

open Match.ShapeSolve
open Board (PointRoom)
open Tangent.Match
local notation "d₀" => shapeSensor board.room board.fit board.small (upperValue board)
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise
local notation "endLevel" => F.grid.firstFace (-Critical.Budget.a*A)
local notation "scanScale" => normalization A (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))
local notation "μ₀" => Sensor.law (d₀) (j+1)

open Tangent.Even
local notation "v₀" => arcDirectionAt (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))

open Board
variable {k : ℕ}

variable {i l : ℕ} {D γ : ℝ}
open Even.Pieces Room
open Shot.Backheat Room
local notation "σ₀" => scanScale X

variable {o p' : ℕ}

theorem short_trial (hw : w ∈ Plate β J A) (hj : j < endIndex) (hl : l ∈ between (stage) N τ j)
    (ht : F.grid.t (l+1) ≤ A^o*F.grid.t 0) (h : Regime C N τ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ} {Y : MatrixData} (ha : |a| ≤ A)
    (hb : |b| ≤ A) (hY : ‖Y‖ ≤ A) (x : Bloc) :
    let z := h.geometry board.fit hg hq
    let p := z.budget h.ready
    let X := Match.ShapeSolve.test p a b Y x
    shortSize (stage) (forward (rad 0) w.2.1.2.1 X) ≤
      A^((o+1)*5+4) * (p.W j*(Readings.size z.size x + peak p ((d₀).rows.series X))) := by
  intro z p X
  have ht' := board.origin_lower hw
  have hA := F.pos
  have h₁ : 2 ≤ A := by linarith only [(stage).large]
  have h₂ : 1 ≤ A := by linarith only [h₁]
  let T := A^(o+1)
  have he : A ≤ T := le_self_pow₀ h₂ (Nat.succ_ne_zero _)
  have hn := h.ready.large
  have hz : (T^2)⁻¹ ≤ z.size := by
    have h₃ : N⁻¹ ≤ N^(-1/50:ℝ) := by
      simpa only [Real.rpow_neg_one] using
        (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (-1:ℝ) ≤ -1/50))
    have h₄ : T⁻¹ ≤ w.2.1.2.1 := (inv_anti₀ hA he).trans (by
      rwa [← one_div,div_le_iff₀' hA])
    rw [←inv_pow,sq]
    exact mul_le_mul h₄ ((inv_anti₀ (zero_lt_one.trans_le hn) (board.fit.low.trans he)).trans h₃)
      (by unfold T; positivity) hg.le
  have hp : (T^3)⁻¹ ≤ p.W j := by
    refine le_trans (inv_anti₀ (by positivity : 0 < A^o) ?_) (board.origin_ratio hj hl ht)
    exact (pow_le_pow_right₀ h₂ (Nat.le_succ _)).trans
      (le_self_pow₀ (h₂.trans he) (by decide : (3:ℕ) ≠ 0))
  have hu := sensor_request (d₀) p x X (h₂.trans he) hz hp
  have hgu : w.2.1.2.1 ≤ 1 := (h.weak hg hq).trans
    (Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num))
  have he' : ‖X‖ ≤ A^2*‖x‖ := test_cost p h₁ ha hb
    ((abs_of_pos hg).le.trans (hgu.trans h₂)) hY x
  have hh := board.scaled_size ht' X
  rw [show scaling w A (rad 0) X * shortSize (stage) (passing w A (rad 0) X) =
    shortSize (stage) (forward (rad 0) w.2.1.2.1 X) from short_scaling _ _ _ _] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left
    (he'.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg A))) (sq_nonneg A)).trans_eq ?_)
  rw [pow_add,pow_mul]
  unfold T
  ring

theorem relay_supply (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (o : ℕ) (τ : ℝ) :
    ∃ d : ℕ, ∀ M : ℝ, ∀ᶠ A in atTop, ∀ {N C J : ℝ}
    {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {w : Input}
    (board : Board (F.pinned r₀) w N τ M), w ∈ Plate β J A →
    ∀ {j l : ℕ} (hj : j < Tangent.Radii.count N A τ),
      level (F.pinned r₀) N τ j ≤ l → l < F.grid.k → F.grid.t (l+1) ≤ A^o*F.grid.t 0 →
      board.SafeCost → (∀ i < j+1, ∀ hi : i ≤ Tangent.Radii.count N A τ, board.Calibrated hi) →
    ∀ (h : Regime C N τ) (hg : 0 < w.2.1.2.1)
      (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ} {Y : MatrixData}, |a| ≤ A → |b| ≤ A → ‖Y‖ ≤ A →
    ∀ x : Bloc,
      let z := h.geometry board.fit hg hq
      let p := z.budget h.ready
      let X := Match.ShapeSolve.test p a b Y x
      let H := p.W j*(Readings.size z.size x + peak p
        ((shapeSensor board.room board.fit board.small (upperValue board)).rows.series X))
      ∀ {k : ℕ} (hk : k ≤ j+1),
        Capped ν₀ 256 (fedValue board (hk.trans hj) X l) (A^d*H/(F.pinned r₀).startTime) ∧
        Capped ν₀ 256 (inputJet board.room.self_of_nhds (Tangent.Radii.radius N A τ 0) X l)
          (A^d*H/(F.pinned r₀).startTime) ∧
        ‖kinetic (forward (Tangent.Radii.radius N A τ 0) w.2.1.2.1 X).2.1‖ ≤ A^d*H := by
  obtain ⟨b,K,hb,hp⟩ := hp
  obtain ⟨r,hr⟩ := shapeGrow (W:=W) q m K
  obtain ⟨t,ht⟩ := shapePrefix (W:=W) q m
  let n := layers τ o + 2
  let a₀ := o*r+5+((o+1)*5+4)
  let b₀ := o*t+1
  let d' := (b₀+38+o+1)*n+a₀
  refine ⟨d',?_⟩
  intro M
  filter_upwards [Method.meshes hp q.setup,shapeEarlyTangent W φ ψ m hB,
    shapeScale W φ ψ m hB, eventually_ge_atTop (responseRate m),
    eventually_ge_atTop (2*max φ.radius ψ.radius),eventually_ge_atTop m.d.φ.radius,
    eventually_ge_atTop (layers τ o:ℝ),eventually_ge_atTop |M|,
    eventually_ge_atTop Reading.report_bound.choose,eventually_ge_atTop (3*(4/β^2)),
    eventually_ge_atTop q.setup.potential,Even.choose_order]
      with A hm hw hpu hR hφ hψ hJ h₁ h₂ h₃ h₄ hord
  obtain ⟨p,hn',hpa,h₅,h₇⟩ := hord
  intro N C J F r₀ w board hP j l hj hl₀ he' hV₀ hs hc h hg hq a b Y ha hb' hy x z p' X H k hk
  let s := F.pinned r₀
  have hp : RateProbes s K := by
    intro i hi y k
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ hb y _) (hm s.grid i hi y k)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  have hL : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hP.1
  have hgu : board.room.self_of_nhds.data.g ≤ 1 :=
    (values board.room.self_of_nhds.pos w.2.1 board.room.self_of_nhds.inside).2.1.trans_le
      ((h.weak hg hq).trans (Real.rpow_le_one_of_one_le_of_nonpos h.ready.large (by norm_num)))
  have hw' : 0 < 2*p := by omega
  have hl := board.level_inside h hj
  have hV : s.grid.t (level s N τ j + 1) ≤ A^o * s.grid.t 0 :=
    (s.grid.increasing (Nat.succ_le_succ hl₀) he').trans hV₀
  have hX := short_trial board hP hj hl hV h hg hq ha hb' hy x
  change shortSize s (forward (Tangent.Radii.radius N A τ 0) w.2.1.2.1 X) ≤ A^((o+1)*5+4)*H at hX
  have hA := s.pos
  have hh : 0 ≤ H := nonneg_of_mul_nonneg_right ((shortSize_nn s _).trans hX) (by positivity)
  have hT := board.origin_depth hj hl hV
  have hf (i : ℕ) (hi : i ≤ j) := board.earlier_time h hj hl hV hi
  have he (i : ℕ) (hi : i ≤ j) : level s N τ i < s.grid.k := board.level_open (hi.trans hj.le)
  have hv := early_walk board hP hφ hψ hj ((Nat.cast_le.mpr hT).trans hJ) hc
    (fun u hu => hpu r₀.property _ hP.1 hu _) hs ((by decide : 128 ≤ 256).trans hn')
    (fun i hi => hw hw' hpa board.room.self_of_nhds hL hgu (he i hi).le hp hX (hr (he i hi) (hf i hi).1)) hX
    (fun i hi _ => (hf i hi).2) (fun i hi => ht (he i hi) (hf i hi).1 hR)
    hk he'.le (ht (s:=s) he' hV₀ hR)
  have hu := linear_growth s (row_growth s h.ready.large board.fit.low h₁ h₂ h₃ h₄ o) h₅ b₀
  have hz : (1+linearTransfer s M N p o b₀)^(k+1)*A^a₀ ≤ A^d' := by
    unfold d'
    rw [pow_add _ _ a₀,pow_mul _ _ n]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine (pow_le_pow_right₀ (le_add_of_nonneg_right
      (linearTransfer_nn s M N p o b₀)) (by unfold n;omega : k+1 ≤ n)).trans ?_
    have hnn := linearTransfer_nn s M N p o b₀
    refine pow_le_pow_left₀ (by positivity) (hu.trans ?_) n
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left h₇ (by positivity)
  have hx : A^(o*r+5)*(A^((o+1)*5+4)*H) ≤ A^d'*H := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hz hh)
    rw [show a₀ = o*r+5+((o+1)*5+4) from rfl, pow_add _ (o*r+5)]
    have hh' := one_le_pow₀ (n:=k+1) (le_add_of_nonneg_right (linearTransfer_nn s M N p o b₀))
    exact le_trans (le_mul_of_one_le_left (by positivity) hh') (le_of_eq (by ring))
  refine ⟨?_,?_,?_⟩
  · obtain ⟨Z,hZ,hZ'⟩ := hv
    refine (show Capped ν₀ 256 (fedValue board (hk.trans hj) X l) _ from
      ⟨Z,hZ.limit hn',hZ'⟩).mono ?_
    apply div_le_div_of_nonneg_right _ s.startTime_pos.le
    unfold a₀ at hz
    rw [pow_add _ (o*r+5)] at hz
    simpa only [mul_assoc,b₀] using mul_le_mul_of_nonneg_right hz hh
  · obtain ⟨Z,hZ,hZ'⟩ := hw hw' hpa board.room.self_of_nhds hL hgu he'.le hp hX (hr (s:=s) he' hV₀)
    exact ⟨Z,(hZ.limit hn').mono (div_le_div_of_nonneg_right hx s.startTime_pos.le),hZ'⟩
  refine le_trans ?_ (hX.trans ((le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (by linarith only [s.large] : 1 ≤ A))).trans hx))
  unfold shortSize
  have := s.startTime_pos
  exact le_add_of_nonneg_left (by positivity)

end ShapeGauges
end Critical.Shield.Method.Vary
end
