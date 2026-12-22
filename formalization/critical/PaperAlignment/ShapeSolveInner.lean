import PaperAlignment.ShapeSolveTwins
import PaperAlignment.ShapeSolveSolo
import Critical.MeterSensorCharge
import Critical.MeterSensorRadial
import PaperAlignment.ShapeSolveRows
import Critical.MeterSensorJoin
import Critical.MeterSensorInner

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveOuterOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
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
local notation "cost₀" => m.cost F.grid (⌊A⌋₊:ℝ) i
local notation "blend" => Critical.TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)
local notation "π₀" => coord (endLevel+1)
local notation "H₀" => UnitTorusL2
open scoped ContinuousMap
local instance solveOuterSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solveOuterBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩



local notation "t₀" => Real.sqrt (F.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

variable {L t : ℝ} {board} {p : Ends}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)

theorem shape_distant_mark (hk : k ≤ endIndex) (hi : i < F.grid.k) (ht : t ∈ F.grid.arc i)
    (hscale : (stageRoom).RingScale hi.le ht γ L) {z : ℕ → Ω}
    (hreach : Reach (stage) i (totalMotion board hk X i z)) (hfar : 32769*(w₀) < dist p.1 p.2) :
    ‖shapeSlot board hk X hi.le ht p z‖ ≤
      (B₀)*(‖kinetic (v₀ X).2.1‖+‖totalMotion board hk X i z‖) := by
  let V := totalMotion board hk X i z
  have hn := zero_le_one.trans hscale.large
  have hr : (t₀) ≤ 2*(w₀) := hscale.delay
  unfold shapeSlot
  rw [norm_neg]
  refine (Shot.relative_far (v₀ X).2.1 V hscale.positive hscale.short hscale.large
    hscale.budget hscale.unit (hscale.side z p.1) (hscale.side z p.2) hfar ?_).trans ?_
  · intro u v hu hv
    have hh : (w₀)+(t₀)+(w₀) < dist p.2 p.1 := by
      rw [dist_comm];linarith only [hfar,hr,hscale.positive]
    rw [← inner_conj_symm,hreach hv hu hh,map_zero]
  · have hb := Shot.ring_cost hscale.large hscale.budget hscale.unit hscale.cost hscale.gate
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hb
      (by norm_num : (0:ℝ) ≤ 16)).trans ?_) (by positivity)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      linarith only [pow_le_pow_right₀ hscale.large (by decide : 5 ≤ 11),
        pow_nonneg hn 5]) (Real.sqrt_nonneg _)

theorem shape_local_pair (hk : k ≤ endIndex) (hi : i < F.grid.k) (ht : t ∈ F.grid.arc i)
    (hscale : (stageRoom).RingScale hi.le ht γ L)
    (hR : 163850*(w₀) ≤ R)
    (hnear : dist p.1 p.2 ≤ 32769*(w₀)) {z z' : ℕ → Ω}
    (hV : ∀ u : H₀, Inside u p.1 (R/5) → (stage).potentialAt i w z u = (stage).potentialAt i w z' u)
    (hT : ∀ u : H₀, Inside u p.1 (R/5) →
      totalMotion board hk X i z u = totalMotion board hk X i z' u) :
    ‖shapeSlot board hk X hi.le ht p z - shapeSlot board hk X hi.le ht p z'‖ ≤
      (B₀)*(‖kinetic (v₀ X).2.1‖+(‖totalMotion board hk X i z‖+‖totalMotion board hk X i z'‖)) := by
  let a := (stageRoom).contact hi.le ht
  have hr : 32770*(w₀) ≤ R/5 := by linarith only [hR]
  have he {u : H₀} (hu : Inside u p.2 (w₀)) : Inside u p.1 (R/5) := by
    filter_upwards [hu] with x hx
    intro hy
    apply hx
    intro ht'
    apply hy
    rw [dist_comm] at hnear
    exact (dist_triangle x p.2 p.1).trans ((add_le_add
      (show dist x p.2 ≤ (w₀) from ht') hnear).trans (by linarith only [hr]))
  unfold shapeSlot
  rw [neg_sub_neg,norm_sub_rev]
  refine Shot.relative_slots (v₀ X).2.1 (totalMotion board hk X i z') (totalMotion board hk X i z)
    hscale.positive hscale.short hscale.large hscale.budget hscale.unit
    hscale.cost hscale.gate (hscale.side z' p.1) (hscale.side z' p.2)
    (hscale.side z p.1) (hscale.side z p.2) (hscale.potential z') (hscale.potential z)
    (hscale.green z) hscale.inverse ?_ ?_ (fun h => False.elim ((not_lt.mpr hnear) h))
  · intro _ u hu
    apply (show (stage).potentialAt i w z (u:H₀) = (stage).potentialAt i w z' (u:H₀) →
        a.b.V z (u:H₀) = a.b.V z' (u:H₀) by
      rw [(stageRoom).potential,(stageRoom).potential];exact fun h => h)
    apply hV
    exact hu.elim (fun h => h.mono (by linarith only [hr,hscale.positive])) he
  · intro u v _ hv
    rw [hT _ (he hv)]

theorem shape_distant_cost (hsc : ShapeScalable board X H c)
    (hk : k ≤ endIndex) (hi : i < F.grid.k) (ht : t ∈ F.grid.arc i)
    (hscale : (stageRoom).RingScale hi.le ht γ L) (hfar : 32769*(w₀) < dist p.1 p.2) :
    Capped ((ν₀).restrict ((stageRoom).safe i)) 4 (shapeSlot board hk X hi.le ht p)
      (ringFee A γ * (3*Real.exp (c*A)*H)) := by
  obtain ⟨Y,hY,hy⟩ := hsc.total_price hk hi
  refine (hY.capped.mono_measure Measure.restrict_le_self).weighted (ringFee_pos A γ) ?_
  rw [ae_restrict_iff' ((stageRoom).safe_meas hi.le)]
  filter_upwards [hy,totalMotion_reach board hk X hi] with z hz hreach hv
  exact (shape_distant_mark (p:=p) hk hi ht hscale (hreach hv) hfar).trans
    (mul_le_mul_of_nonneg_left ((hz hv).trans (le_abs_self _)) (ringFee_pos A γ))

theorem shape_twins_cost 
    (hsc : ShapeScalable board X H c) (h : Regime C N τ)
    (hk : k ≤ endIndex) (hw : w ∈ Plate β J A) (hi : i < F.grid.k)
    (ht : t ∈ F.grid.arc i) (hscale : (stageRoom).RingScale hi.le ht γ L)
    (hτ : 0 < τ) (hts : rad k ≤ Real.exp t) {F' : ℝ} (hF : nearThreshold m (blend) M ≤ F')
    (hr : Cubic.Warm.zone N F' τ (radiusTime t) ≤ R)
    (hdep : 20*m.dependency ≤ 163850*L)
    (hR : dist p.1 p.2 ≤ 32769*(w₀) → 163850*(w₀) ≤ R) :
    let S := (stageRoom).safe i
    let V := shapeSlot board hk X hi.le ht p
    Capped ((twins W (Metric.closedBall p.1 R)).restrict (S ×ˢ S)) 4
      (fun z => V z.1 - V z.2)
      (ringFee A γ * (3*Real.exp (c*A)*H+3*Real.exp (c*A)*H)) := by
  intro S V
  let U := Metric.closedBall p.1 R
  let μ := twins W U
  have hm₀ := (OffBall.rawInfo W U).le
  have h₁ := Twin.first ν₀ hm₀
  have h₂ := Twin.second ν₀ hm₀
  obtain ⟨Y,hY,hy⟩ := hsc.total_price hk hi
  have hy' : Bound μ 4 (fun z => Y z.1 + Y z.2)
      (3*Real.exp (c*A)*H+3*Real.exp (c*A)*H) :=
    (hY.lift _ h₁).add (hY.lift _ h₂) (by decide)
  refine (hy'.capped.mono_measure Measure.restrict_le_self).weighted (ringFee_pos A γ) ?_
  rw [ae_restrict_iff' (((stageRoom).safe_meas hi.le).prod ((stageRoom).safe_meas hi.le))]
  have hl := totalMotion_reach board hk X hi
  have hm' := h₁.quasiMeasurePreserving.ae (hy.and hl)
  have hn' := h₂.quasiMeasurePreserving.ae (hy.and hl)
  by_cases he : dist p.1 p.2 ≤ 32769*(w₀)
  · have hrt : Real.sqrt (radiusTime t) = Real.exp t :=
      Real.sqrt_sq (Real.exp_pos _).le
    have hq : F.grid.t i ≤ radiusTime t := by
      have hh := (F.grid.onArc hi.le ht).before
      change F.grid.t i ≤ RealAxis.HeatSymbol.time (-t) at hh
      rw [RealAxis.HeatSymbol.time,neg_neg] at hh
      exact hh
    have hv : (20*m.dependency)*A*Real.sqrt (radiusTime t) ≤ R := by
      rw [hrt]
      refine le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hdep F.pos.le) (Real.exp_pos _).le) ?_
      refine le_trans ?_ (hR he)
      exact le_of_eq (by ring)
    filter_upwards [hm',hn',totalMotion_twin board h hτ hk X hw hi (hts.trans_eq hrt.symm)
      hq hF hr hv p.1]
      with z hq hf hz hv
    refine (shape_local_pair hk hi ht hscale (hR he) he hz.1 (hz.2 hv.1 hv.2)).trans
      (mul_le_mul_of_nonneg_left ?_ (ringFee_pos A γ))
    exact le_trans (by linarith only [hq.1 hv.1,hf.1 hv.2,norm_nonneg (kinetic (v₀ X).2.1)])
      (show Y z.1 + Y z.2 ≤ ‖Y z.1 + Y z.2‖ from le_abs_self _)
  filter_upwards [hm',hn'] with z hq hf hv
  have hx := lt_of_not_ge he
  refine (norm_sub_le _ _).trans ((add_le_add
    (shape_distant_mark hk hi ht hscale (hq.2 hv.1) hx)
    (shape_distant_mark hk hi ht hscale (hf.2 hv.2) hx)).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left ((add_le_add (hq.1 hv.1) (hf.1 hv.2)).trans (le_abs_self _)) (ringFee_pos A γ)

end ShapeGauges
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveInnerOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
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

variable {i l : ℕ} {D γ L D₁ : ℝ}
open Even.Pieces Room
local notation "cost₀" => m.cost F.grid (⌊A⌋₊:ℝ) i
local notation "blend" => Critical.TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)
local notation "π₀" => coord (endLevel+1)
local notation "H₀" => UnitTorusL2
open scoped ContinuousMap
local instance solveInnerSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solveInnerBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

def EighthTests (X : Bloc) {j : ℕ} (hj : j < endIndex) (H : ℝ) : Prop :=
  ∀ l, ∀ hl : l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b, ∀ hx : b ∈ F.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) →
      let h₁ := hl.2.trans ((stage).scheduled board.fit board.small hj).bound
      ∀ p : Ends, Capped ν₀ 8 (kept board (lagged hj) X h₁ hx p)
        (Cubic.Warm.reach N*H/(radiusTime b)^3/4)

def SilentTests (X : Bloc) {j : ℕ} (hj : j < endIndex) (g H c d' D₁ : ℝ) : Prop :=
  ∀ l, ∀ hl : l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b, ∀ hx : b ∈ F.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) →
      let h₁ := hl.2.trans ((stage).scheduled board.fit board.small hj).bound
      ∀ p : Ends, dist p.1 p.2 ≤ D₁*A*Real.exp b →
        QuietWindow W ((stageRoom).safe l ∩ {z | Rest (stageRoom) (nearFace (stage) N τ j) l p.1 (A^3*Real.exp b) z})
        (kept board (lagged hj) X h₁ hx p)
        p N τ c d' (radiusTime b) (insertionRate N*g^2*H/(radiusTime b)^3/8) (D₁*A*Real.exp b)


def InnerTests (X : Bloc) {j : ℕ} (hj : j < endIndex) (g H c d' D₁ : ℝ) : Prop :=
  ∀ l, ∀ hl : l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b, ∀ hx : b ∈ F.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) →
      let h₁ := hl.2.trans ((stage).scheduled board.fit board.small hj).bound
      ∀ p : Ends, dist p.1 p.2 ≤ D₁*A*Real.exp b →
        InnerWindow W ((stageRoom).safe l) (shapeSlot board (lagged hj) X h₁ hx p)
        p N τ c d' (radiusTime b) (insertionRate N*g^2*H/(radiusTime b)^3/4) (D₁*A*Real.exp b)


variable {board} {F' : ℝ}

theorem InnerTests.paired {hj : j < endIndex}
    (h : InnerTests board X hj w.2.1.2.1 H c F' (163850*L))
    (hdep : 20*m.dependency ≤ 163850*L)
    (hr : Regime C N τ) (hτ : 0 < τ) (hF : nearThreshold m (blend) M ≤ F')
    (hu : β ≤ 1/100000000) (hw : w ∈ Plate β J A)
    (hsc : ShapeScalable board X H (historyExponent m+52))
    (hc : 54000+2*(historyExponent m+52) ≤ γ)
    (hf : ∀ {l} (hl : l < F.grid.k) {t : ℝ} (ht : t ∈ F.grid.arc l), t ≤ -A/100 →
      (stageRoom).RingScale hl.le ht γ L) (hh : 0 ≤ H)
    (h₈ : EighthTests board X hj H) :
    SlotProof board hj X w.2.1.2.1 H c F' := by
  intro l hl t hx h₂ h₁ p
  refine ⟨h₈ l hl t hx h₂ p,?_⟩
  have ha := board.fit.positive.le.trans board.fit.low
  obtain ⟨_,_,hg,_⟩ := Room.unmarked_strength hw ha
  have ht : radiusTime t ≤ 1 := by
    have hu := (stageRoom).observation_time h₁ hx
    change RealAxis.HeatSymbol.time (-t) ≤ 1 at hu
    rw [RealAxis.HeatSymbol.time,neg_neg] at hu
    exact hu
  have hb : t ≤ -A/100 := le_trans h₂.2 (by linarith only [board.radius_upper hj])
  have hi := before_finish (stage) h₁ hx hb hu
  have hscale := hf hi hx hb
  have hcost := ringFee_price ha hc hh
  have he := (exclusion_rates (c:=c) (d:=F') board.fit.positive.le board.fit.low hg
    (Alarm.Mass.pos t) ht hh).2
  have hpos : 0 < L*A*Real.exp t := hscale.positive
  have ht₀ : rad (j-1) ≤ Real.exp t :=
    (board.fit.site_le hr (Nat.sub_le _ _) hj.le).trans
      ((Real.exp_log (board.fit.pos hj.le)).symm.le.trans (Real.exp_le_exp.mpr h₂.1))
  have hdist (hp : dist p.1 p.2 ≤ 32769*(L*A*Real.exp t)) :
      dist p.1 p.2 ≤ 163850*L*A*Real.exp t := by linarith only [hp,hpos]
  constructor
  · intro R hR hx'
    by_cases hnear : dist p.1 p.2 ≤ 32769*(L*A*Real.exp t)
    · exact (h l hl t hx h₂ p (hdist hnear)).long R hR
        (by linarith only [hnear,hpos,hx']) hx'
    have hm := shape_distant_cost hsc (lagged hj) hi hx hscale
      (p:=p) (lt_of_not_ge hnear)
    refine hm.mono (le_trans ?_ (he R))
    refine le_trans ?_ (le_trans hcost ?_)
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (ringFee_pos _ _)
    · linarith only [mul_nonneg (Real.exp_pos (-320*A)).le hh]
  · intro R hR
    by_cases hnear : dist p.1 p.2 ≤ 32769*(L*A*Real.exp t) ∧ R < 163850*L*A*Real.exp t
    · exact (h l hl t hx h₂ p (hdist hnear.1)).diagonal R hR hnear.2
    have hm := shape_twins_cost hsc hr (lagged hj) hw hi hx hscale hτ ht₀ hF hR
      hdep (p:=p) (fun hp => by
        have h₃ := le_of_not_gt (fun h' => hnear ⟨hp,h'⟩)
        linarith only [h₃])
    exact hm.mono (hcost.trans (div_le_div_of_nonneg_right (he R) (by norm_num)))

theorem SilentTests.inner (hr : Regime C N τ) {hj : j < endIndex}
    (h : SilentTests board X hj w.2.1.2.1 H c F' D₁)
    (hp : board.Pulses) (hv : ∀ {l : ℕ}, ∀ (hl : l ≤ F.grid.k) {y : ℝ} (hy : y ∈ F.grid.arc l),
      ∃ b : Shot.MotionData (stage) ((shapeMotion board (Board.lagged hj) X).response l),
        b.Transports ((stageRoom).contact hl hy).G ∧ b.Transports ((stageRoom).contact hl hy).fixedG) (hw : w ∈ Plate β J A) (hu : β ≤ 1/100000000)
    (hA : Room.startFactor B ≤ A) (ha : 4 ≤ A)
    (hc : 0 < c) (he : c*D₁ ≤ 1/3200) (hf : 0 ≤ F') (hh : 0 ≤ H)
    (hcost : ∀ {i : ℝ}, 0 ≤ i → i ≤ q.setup.loss.K*A →
      i*((2*(A^(awakeDepth τ+1+3)+2)+1)^4*Real.exp (-(1/50)*A)) ≤ Real.exp (-(1/100)*A))
    (h₂ : 2*Real.exp (-(1/100)*A) ≤ Real.exp (-(1/200)*A))
    (h₆ : 16*A^6*Real.exp (-(1/3200)*A) ≤ 1)
    (h₈ : EighthTests board X hj H) : InnerTests board X hj w.2.1.2.1 H c F' D₁ := by
  intro l hl t hx ht h₁ p hnear
  have hb : t ≤ -A/100 := ht.2.trans (by linarith only [board.radius_upper hj])
  have hi := before_finish (stage) h₁ hx hb hu
  obtain ⟨E,hE,hm,hq⟩ := board.awake_rest_event hr hj hp hl hi hx ht.2 hA ha hcost p.1
  have hq' : (stageRoom).safe l ∩ Eᶜ ⊆ (stageRoom).safe l ∩
      {z | Rest (stageRoom) (nearFace (stage) N τ j) l p.1 (A^3*Real.exp t) z} :=
    fun z hz => ⟨hz.1,hq z hz.2⟩
  have hm' := (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)).trans h₂
  obtain ⟨b,hb',_⟩ := hv h₁ hx
  have h₇ := (h₈ l hl t hx ht p).bound (kept_measurable (lagged hj) X h₁ hx p hb')
  obtain ⟨_,_,hg,_⟩ := Room.unmarked_strength hw (board.fit.positive.le.trans board.fit.low)
  have hk := h l hl t hx ht p hnear
  have hy (R : ℝ) (hR : R < D₁*A*Real.exp t) :=
    awake_price board.fit.positive.le board.fit.low hg hh (Alarm.Mass.pos t) hc he hf
      (show R ≤ D₁*A*Real.sqrt (radiusTime t) by rw [radiusTime,Real.sqrt_sq (Real.exp_pos _).le];exact hR.le) h₆
  have hs := (stageRoom).safe_meas h₁
  constructor
  · intro R hR hL hD
    have h₃ := Twin.awake (A:=A) h₇ hs hE hq'
      (le_trans (le_mul_of_one_le_left measureReal_nonneg (by norm_num : (1:ℝ) ≤ 2)) hm')
      (hk.long R hR hL hD) (by linarith only [hy R hL,mul_nonneg h₇.pos (Real.exp_pos (-(1/1600)*A)).le])
    refine (h₃.major ?_).mono (by linarith only [])
    filter_upwards [ae_restrict_mem hs] with z hz
    rw [kept_eq,Set.indicator_of_mem hz]
  · intro R hR hL
    have h₃ := Twin.awake_pair (hm:=(OffBall.rawInfo W (Metric.closedBall p.1 R)).le)
      (A:=A) h₇ hs hE hq' hm' (hk.diagonal R hR hL) (hy R hL)
    refine (h₃.major ?_).mono (by linarith only [])
    filter_upwards [ae_restrict_mem (hs.prod hs)] with z hz
    rw [kept_eq,Set.indicator_of_mem hz.1,Set.indicator_of_mem hz.2]

end ShapeGauges
end Critical.Shield.Method.Vary
end
