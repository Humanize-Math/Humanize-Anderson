import PaperAlignment.ShapeSolveCharge
import PaperAlignment.ShapeSolveOptic
import PaperAlignment.ShapeSolveInner
import PaperAlignment.ShapeSolveWork
import PaperAlignment.ShapeChordFirstApplied
import PaperAlignment.ShapeSolveSolo
import Critical.TangentThermalEarly
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveEighthSeedOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1200000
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
local notation "cost₀" => m.cost (Gauge.grid (stage)) (⌊A⌋₊:ℝ) i
local notation "blend" => Critical.TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)
local notation "π₀" => coord (endLevel+1)
local notation "H₀" => UnitTorusL2
open scoped ContinuousMap
local instance solveEighthSeedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solveEighthSeedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Shot.Thermal Shot.Backheat
open scoped Classical
open Shot
local notation "Z₀" => (ℕ → Ω)
local notation "Dᵣ" => UnitTorusDomain
local notation "sizeᵢ" => A^3*(rad i)

variable {o n r : ℕ} {L : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]
local notation "PT" => UnitTorus × UnitTorus
open Move

open Tangent.Origin Outer Outer.Start Outer.Modulation
variable {K a₀ b₀ t S : ℝ} {Y : MatrixData}

theorem mixed_rates (ht : 100 ≤ t) (hk : K ≤ t) (hK : 0 ≤ K) (hg : 0 < g) (hu : g ≤ 1/100)
    (hi : 1 ≤ (2*g)*t^50) (hf : g^2*t^100 ≤ 64) (ha : |a₀| ≤ t^(-79:ℤ))
    (hb : |b₀| ≤ K*(g^2)^2) (hy : ‖Y‖ ≤ K/200*g^2) :
    |a₀| ≤ g/t^2 ∧ |b₀/g| ≤ g/t^2 ∧ ‖Y‖ ≤ g/t^2 := by
  have hp : 0 < t := by linarith only [ht]
  have hw : 1 ≤ t := by linarith only [ht]
  have hs : t^(-79:ℤ) ≤ g/t^2 := by
    rw [show (-79:ℤ) = -((79:ℕ):ℤ) by norm_num,zpow_neg,zpow_natCast,
      inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have hn : 2*t^52 ≤ t^79 := by
      refine le_trans ?_ (pow_le_pow_right₀ hw (by decide : 53 ≤ 79))
      rw [pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ t^52 by positivity),
        show 0 ≤ t^52 by positivity]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hn hg.le)
    linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg t)]
  have he : K*g^2 ≤ g/t^2 := (box_tiny ht hk hf).trans
    ((zpow_le_zpow_right₀ hw (by norm_num : (-81:ℤ) ≤ -79)).trans hs)
  have hc := box_width hg hu hK hb
  refine ⟨ha.trans hs,hc.trans ?_,hy.trans ?_⟩
  · linarith only [he,show 0 ≤ K*g^2 by positivity]
  linarith only [he,show 0 ≤ K*g^2 by positivity]

theorem mixed_start (p : Tangent.Budget) (x : Bloc) (hg : 0 < p.g) (ht : 0 < t)
    (ha : |a₀| ≤ p.g/t^2) (hb : |b₀/p.g| ≤ p.g/t^2) (hy : ‖Y‖ ≤ p.g/t^2)
    (hH : Readings.size (p.g/t^2) x ≤ H) :
    let X := Match.ShapeSolve.test p a₀ b₀ Y x
    |X.1| *(p.g/t^2) ≤ H ∧ |X.2.1| ≤ H ∧ |X.2.2.1/(2*p.g)| ≤ H ∧ ‖X.2.2.2‖ ≤ H := by
  intro X
  change |x.1| * (p.g/t^2) + (|x.2.1| + |x.2.2.1| + abs ‖x.2.2.2‖) ≤ H at hH
  rw [abs_of_nonneg (norm_nonneg _)] at hH
  have h₁ := abs_nonneg x.2.1
  have h₂ := abs_nonneg x.2.2.1
  have h₃ := norm_nonneg x.2.2.2
  have h₄ : 0 ≤ |x.1| *(p.g/t^2) := by positivity
  refine ⟨?_,?_,?_,?_⟩
  · change |x.1| *(p.g/t^2) ≤ H
    linarith only [h₁,h₂,h₃,hH]
  · change |x.1*a₀+x.2.1| ≤ H
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith only [mul_le_mul_of_nonneg_left ha (abs_nonneg x.1),hH,h₂,h₃]
  · change |(x.1*b₀+p.g*x.2.2.1)/(2*p.g)| ≤ H
    rw [show (x.1*b₀+p.g*x.2.2.1)/(2*p.g) = (x.1*(b₀/p.g)+x.2.2.1)/2 by field_simp <;> ring,
      abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith only [mul_le_mul_of_nonneg_left hb (abs_nonneg x.1),hH,h₁,h₂,h₃,h₄]
  · change ‖x.1 • Y + x.2.2.2‖ ≤ H
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    linarith only [mul_le_mul_of_nonneg_left hy (abs_nonneg x.1),hH,h₁,h₂]

def opticFee (R : ℝ) := |graphPrice R| + R*R + |Start.pairPrice R R| + 1

theorem optic_fee_pos (R : ℝ) : 0 < opticFee R := by
  unfold opticFee
  linarith only [abs_nonneg (graphPrice R),sq_nonneg R,abs_nonneg (Start.pairPrice R R)]

theorem optic_cost (R : ℝ) (X : Bloc) (hg : 0 < g) (hs : 0 < σ)
    (ht : 0 < t) (hS : 0 < S) (hD : 1 ≤ D) (hs' : S ≤ D*σ^2)
    (hx : |X.1| *(g/t^2) ≤ H ∧ |X.2.1| ≤ H ∧ |X.2.2.1/(2*g)| ≤ H ∧ ‖X.2.2.2‖ ≤ H) :
    let v := arcDirectionAt σ g X
    4*((graphPrice R+1)*‖kinetic v.2.1‖ + (|S*v.2.1.1| * (R*R+1)
      + |v.2.1.2.1| * (Start.pairPrice R R+1) + |X.1| * ((Start.pairPrice R R+1)*(g/(t/2)^2)))) ≤
        28*opticFee R*D*H := by
  intro v
  obtain ⟨ha,hb,hc,hd⟩ := hx
  have h₀ : 0 ≤ H := (abs_nonneg _).trans hb
  have h₁ := le_mul_of_one_le_left h₀ hD
  have h₂ : |S*v.2.1.1| ≤ D*H := by
    change |S*(X.2.1/σ^2)| ≤ _
    rw [abs_mul,abs_of_pos hS,abs_div,abs_of_pos (sq_pos_of_pos hs)]
    refine (mul_le_mul_of_nonneg_right hs' (by positivity : 0 ≤ |X.2.1|/σ^2)).trans ?_
    rw [mul_assoc,mul_div_cancel₀ _ (sq_pos_of_pos hs).ne']
    exact mul_le_mul_of_nonneg_left hb (zero_le_one.trans hD)
  have h₃ : |X.1| *(g/(t/2)^2) ≤ 4*(D*H) := by
    rw [show g/(t/2)^2=4*(g/t^2) by ring,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ha.trans h₁) (by norm_num)
  have hp := (optic_fee_pos R).le
  have he : graphPrice R + 1 ≤ opticFee R := by
    unfold opticFee
    linarith only [le_abs_self (graphPrice R),sq_nonneg R,abs_nonneg (Start.pairPrice R R)]
  have hf : R*R+1 ≤ opticFee R := by
    unfold opticFee
    linarith only [abs_nonneg (graphPrice R),abs_nonneg (Start.pairPrice R R)]
  have hi : Start.pairPrice R R+1 ≤ opticFee R := by
    unfold opticFee
    linarith only [le_abs_self (Start.pairPrice R R),sq_nonneg R,abs_nonneg (graphPrice R)]
  change ‖kinetic v.2.1‖ ≤ H at hd
  change |v.2.1.2.1| ≤ H at hc
  have hh := mul_le_mul he (hd.trans h₁) (norm_nonneg _) hp
  have hm := mul_le_mul h₂ hf (by nlinarith only [sq_nonneg R]) (h₀.trans h₁)
  have hb' := mul_le_mul_of_nonneg_right hi (abs_nonneg v.2.1.2.1)
  have hl := mul_le_mul_of_nonneg_left (hc.trans h₁) hp
  have hy := mul_le_mul_of_nonneg_right hi (show 0 ≤ |X.1| *(g/(t/2)^2) by positivity)
  have hz := mul_le_mul_of_nonneg_left h₃ hp
  linarith only [hh,hm,hb',hl,hy,hz]


theorem initial_kept (r : (stage).Optic y l) (X : Bloc) (u : Ends) :
    kept board (Nat.zero_le (endIndex)) X r.bound r.arc u =
      ((stageRoom).safe l).indicator (r.rawDirection (stageRoom) (v₀ X)
        (inputJet (stageRoom) (rad 0) X l) u) := by
  funext z
  have he : (shapeMotion board (Nat.zero_le endIndex) X).response l z = 0 :=
    board.response_empty X l z
  by_cases hz : z ∈ (stageRoom).safe l
  · simp only [kept,Shot.keptMark,Set.indicator_of_mem hz,he,smul_zero,
      sub_zero,Optic.rawDirection]
  simp only [kept,Shot.keptMark,Set.indicator_of_not_mem hz]

theorem initial_weight (h : Regime C N τ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (x X : Bloc) :
    let z := h.geometry board.fit hg hq
    let p := z.budget h.ready
    Readings.size (w.2.1.2.1/(root N)^2) x ≤ rowNeed board p z.size x X 0 := by
  intro z p
  have hh := Blocks.le_peak (p := p) (s := (d₀).rows.series X) 0 (Nat.zero_le _)
  rw [p.origin,mul_one] at hh
  have hp := ((d₀).nonnegative X 0 (Nat.zero_le _)).1.trans hh
  rw [div_eq_mul_inv,Tangent.Origin.square (zero_lt_one.trans board.fit.positive),rowNeed,p.origin,one_mul]
  exact le_add_of_nonneg_right hp

theorem initial_eighth (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ)
    (hu : β ≤ 1/100000000) (K : ℝ) :
    ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {x₀ : State}
    {τ M C : ℝ} (board : Board (F.pinned r₀) (-A,x₀,0) A τ M),
    τ ≤ 1/5000000000 → board.Pulses → (-A,x₀,0) ∈ Plate β J A →
    (F.pinned r₀).FreeLevel x₀ →
    ∀ (h : Regime C A τ) (hg : 0 < x₀.2.1) (hq : x₀.2.1^2 * A ≤ 64)
      {a b : ℝ} {Y : MatrixData},
    let d := shapeSensor board.room board.fit board.small (upperValue board)
    Centered d.rows (Real.exp A) (K*(x₀.2.1^2)^2) (K/200*x₀.2.1^2) a b Y →
    ∀ (x : Bloc) (hj : 0 < Tangent.Radii.count A A τ),
      let z := h.geometry board.fit hg hq
      let p := z.budget h.ready
      let X := Match.ShapeSolve.test p a b Y x
      EighthTests board X hj (rowNeed board p z.size x X 0) := by
  obtain ⟨C₀,hC,h⟩ := first_box W φ ψ m B J hu
  let L := max K C₀
  have hL : 0 < L := hC.trans_le (le_max_right _ _)
  have hk : K ≤ L := le_max_left _ _
  obtain ⟨C₁,R,h₀',hR,hf⟩ := Optic.chord_flight W φ ψ m B J
  obtain ⟨D,hD,hr⟩ := Optic.raw_direction_price q.beta
  have hR' := optic_fee_pos R
  filter_upwards [h L (le_max_right _ _),hf,Optic.chord_area W m B,Optic.expansion,
    reach_cost (K:=D*(28*opticFee R)),grows.eventually (eventually_ge_atTop (100:ℝ)),
    grows.eventually (eventually_ge_atTop L),eventually_ge_atTop (640000:ℝ)]
    with A hb hflight harea hext hl hn hm hA F r₀ x₀ τ M C board he hp hy hFree h hg hq
      a b Y d ht x hj z p X l hi t hx htime h₁ u
  let s := F.pinned r₀
  let h₀ := board.room.self_of_nhds
  let r : s.Optic t l := ⟨h₁,hx⟩
  let g := x₀.2.1
  let σ := Tangent.Radii.radius A A τ 0
  let H := rowNeed board p z.size x X 0
  have hN := zero_lt_one.trans board.fit.positive
  have hi' := board.early_steps h hi.2 hj htime (hext he)
  have hc : h₀.Activation l (Real.exp (-β*A)) := by
    intro k hkl i
    exact (hp hj k (hkl.trans_le hi.2) i).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [board.small]) s.pos.le))
  obtain ⟨hF,_⟩ := hflight r₀.property h₀ r hi'.2 hi'.1 hy hc
  have hZ := harea h₀ r hi'.2 hi'.1 hc
  have hv : h₀.data.g = g := (values h₀.pos x₀ h₀.inside).2.1
  have hy' := initial_weight board h hg hq x X
  have hb' := ht.variance.trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _))
  have hz := ht.kinetic.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hk (by norm_num : (0:ℝ) ≤ 200)) (sq_nonneg _))
  obtain ⟨ha',he'⟩ := board.first_probe hFree hp
  have he'' := he'.trans (Real.exp_le_exp.mpr (show -100*A ≤ -A by linarith only [hA]))
  have h₂ := (hb board.room board.fit (upperValue board) hy hq ha' he'' a b Y hb' hz ht.mass).1
  have hg' : g^2*root A^100 ≤ 64 := by rw [hundred hN]; exact hq
  have hg₀ : g ≤ 1/100 := by
    change g^2*A ≤ 64 at hq
    nlinarith only [mul_le_mul_of_nonneg_right hA (sq_nonneg g),hq]
  obtain ⟨ha,hb,hY⟩ := mixed_rates hn hm hL.le hg hg₀ (inverse_strength hy board.fit hg) hg' h₂ hb' hz
  have h₃ := mixed_start (Y:=Y) (a₀:=a) (b₀:=b) (H:=H) p x hg (by linarith only [hn] : 0 < root A) ha hb hY hy'
  have hH : 0 ≤ H := (abs_nonneg X.2.1).trans h₃.2.1
  have hs : 1 ≤ A^τ := Real.one_le_rpow board.fit.positive.le board.fit.power.le
  have hS : Real.exp t/2 ≤ (A^τ)^2*σ :=
    (half_le_self (Real.exp_pos _).le).trans hi'.2.right
  have hS' : (r.contact h₀).S ≤ ((A^τ)^2)^2*σ^2 := by
    rw [r.size,←mul_pow]
    exact pow_le_pow_left₀ (by positivity) hS 2
  let v := arcDirectionAt σ g X
  have hu' := hF.response_bound hZ v X.1
  rw [hv] at hu'
  have hb₀ := hu'.less (optic_cost R X hg (board.fit.pos (Nat.zero_le _))
    (by linarith only [hn] : 0 < root A) (r.contact h₀).positive (one_le_pow₀ (one_le_pow₀ hs)) hS' h₃)
  have hm' := (finite_inputJet h₀ board.room h₁ σ X).aestronglyMeasurable
  have h₄ := hr r h₀ (v:=v) (board.narrow (by linarith only [hA]) hj htime.2) hm' hb₀ u
  change Capped _ 8 (kept board (Nat.zero_le _) X r.bound r.arc u) _
  rw [initial_kept board r X u]
  refine (release_early h₄ (h₀.safe_meas h₁) (by decide : 8 ≤ 128)).mono ?_
  have h₅ : D*(28*opticFee R)*((A^τ)^2)^2 ≤ Cubic.Warm.reach A/4 := by
    have hh := hl he
    rw [mul_assoc (D*(28*opticFee R)),← pow_mul,← pow_add] at hh
    rw [← pow_mul]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by decide : 2*2 ≤ 8*5+2))
      (by positivity : 0 ≤ D*(28*opticFee R))).trans (hh.trans ?_)
    have hpos : 0 ≤ Cubic.Warm.reach A := by unfold Cubic.Warm.reach; positivity
    linarith only [hpos]
  rw [show D*(28*opticFee R*((A^τ)^2)^2*H) = D*(28*opticFee R)*((A^τ)^2)^2*H by ring]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₅ hH)
    (pow_nonneg (Alarm.Mass.pos t).le 3)).trans_eq (by ring)

end ShapeGauges
end Critical.Shield.Method.Vary
end
