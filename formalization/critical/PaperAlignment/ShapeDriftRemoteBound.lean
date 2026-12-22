import PaperAlignment.ShapeDriftRemote
import PaperAlignment.ShapeSolveCoord

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instDriftExteriorMoveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000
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
local notation "j₀" => F.grid.firstFace (-Critical.Budget.a*A)
namespace Move
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise ContinuousMap
open Board
open Tangent.Even Even.Pieces
variable {k i : ℕ} {K : ℝ}
local notation "endLevel" => Seed.Mesh.firstFace (Gauge.grid (F.pinned r₀)) (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A τ j
local notation "lag" => lattice N A τ (j+1)
local notation "L₁" => annulus N τ
local notation "C₁" => FreeSum.Cell (ord)
local notation "PT" => UnitTorus × UnitTorus
local notation "rₓ" => Tangent.Radii.radius N A τ 0
local notation "restart₀" => installed_pair board.room board.fit board.small
  (upperValue board) (oldValue board)
local notation "μ₀" => Sensor.law (d₀) (j+1)
local notation "site" => shapeCell board.room board.fit board.small
local instance instDriftExteriorMoveSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance instDriftExteriorMoveBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open FreeSum
open Metric

open Shot.Backheat Room
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)
local notation "Q₀" => FreeSum.allowance N τ
local notation "K₀" => localCap N τ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))

open OffBall
local instance instDriftJointOutside :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
variable {κ Y : ℝ}

private theorem outside_whirl_eq (hj : j < endIndex) (X : Bloc) (t : UnitTorus) : (fun z => stepDirection board hj X z t) = whirl (board.slice_order hj)
      (fun i z => (-normalization A (rₓ) w.2.1.2.1 X)*rowValue board hj X t i z) (board.rowNoise hj t) (board.rowBasis hj t)
      (fun i z => (-normalization A (rₓ) w.2.1.2.1 X) • rowGradient board hj X t i z) (board.rowDen hj) :=
    funext fun z => (whirl_scale _ _ _ _ _ _ _ z).symm

private theorem independent_exterior [NeZero (ord)] (hj : j < endIndex)
    {v : View (ord) N τ} {t : UnitTorus} (h : board.Patterns hj v t g κ Y)
    (hv : v.old = (1/(ord:ℝ))^2)
    (hr : board.RowBudget) (h₁ : Reading.report_bound.choose ≤ N)
    (hq : Shortage N τ M) (hu : τ ≤ 1) (hg : 0 < g) (hM : 1 ≤ M)
    (hc : Clearance N τ (c₁) (ord) (L₁))
    (hk : FreeSum.colours (FreeSum.depth N (c₁))^2 ≤ Q₀)
    {α L : ℝ} (hunit : ∀ i, ‖board.rowBasis hj t i‖ ≤ 1) 
    (Z : C₁ → (ℕ → Ω) → ℝ) (P₀ : C₁ → (ℕ → Ω) → D₀)
    (hP : ∀ᵐ z ∂ν₀, ∀ k a, Supported (P₀ k z a) (closedBall (tile t k) ((σ₁)/16)))
    (hfee : ∀ I : Finset (C₁), (I.card:ℝ) ≤ Q₀ → FreeSum.Bill (ν₀)
      (localEnvelope (board.slice_order hj) Z (board.rowNoise hj t) P₀ I (board.rowDen hj)) α)
    (V : (ℕ → Ω) → D₀) (hV : V = whirl (board.slice_order hj) Z
      (board.rowNoise hj t) (board.rowBasis hj t) P₀ (board.rowDen hj))
    (ht : StronglyMeasurable V) (hy : Bound (ν₀) 256 V L)
    (p : PT) :
    let δ := Real.exp (-κ*(dist p.1 p.2/(1/(ord:ℝ))))
    Bound (ν₀) 128 (fun z => v.greenForm p (board.rowTest hj.le z (V z)))
      (2*(g*δ/N^10+g*δ*Y)*α +
        ((M₀)*L)*Real.exp (-((historyExponent m+62)*A))) := by
  intro δ
  obtain ⟨i,hp⟩ := View.closure_tile (ord) t p.1
  have hw : (σ₁) ≤ (FreeSum.depth N (c₁):ℝ)/(ord:ℝ) :=
    (le_mul_of_one_le_left hc.width.le (show (1:ℝ) ≤ 2 by norm_num)).trans hc.distance
  have hl₀ : 1 ≤ Q₀ := le_trans (by norm_num : (1:ℝ) ≤ 4096) hc.large
  have hcost : Y ≤ N/16 := by
    have hc' : 1 ≤ cellPrice N M := by
      exact one_le_pow₀ (by linarith only [abs_nonneg (M*Real.log N)] : (1:ℝ) ≤ 2*(|M*Real.log N|+1))
    exact (le_mul_of_one_le_left h.size hc').trans (h.point_cost.trans
      (div_le_div_of_nonneg_right (cap_small hq hu) (by norm_num)))
  obtain ⟨S,hS,hd,hz,_⟩ := h.regular
  have hl' := hq.scale
  have hm : StronglyMeasurable (fun z => board.rowTest hj.le z (V z)) :=
    (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
      ((board.rowTest_regular hj.le).1.prodMk ht)
  exact green_weight (F:=board.rowTest hj.le) (E:=board.rowBasis hj t) (P:=P₀)
    (Y:=Z) (Z:=board.rowNoise hj t) (board.slice_order hj) (board.rowDen hj) i hunit hc.width.le
    (board.beams_basis hj t hl') hP h.positive hq.large hg
    h.small h.size hcost hM h.wide p hp (Real.exp_pos _) le_rfl hz hS hd (Real.exp_pos _).le
    (board.green_maximum hr hj hv h₁ p)
    ((aperture_card hw).trans hk) hl₀ hfee
    V hy ((v.greenForm p).continuous.comp_stronglyMeasurable hm).measurable hV


omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem outside_partial {k : ℕ} (f : (ℕ → Ω) → UnitTorus → Directions k)
    (hf : StronglyMeasurable (fun u : UnitTorus × (ℕ → Ω) => f u.2 u.1))
    (t : UnitTorus) : StronglyMeasurable (fun z => f z t) :=
  hf.comp_measurable ((measurable_const (a:=t)).prodMk measurable_id)

theorem shape_green_exterior [NeZero (ord)] (hj : j < endIndex)
    {v : View (ord) N τ} {t : UnitTorus} (h : board.Patterns hj v t g κ Y)
    (hv : v.old = (1/(ord:ℝ))^2)
    (hr : board.RowBudget) (h₁ : Reading.report_bound.choose ≤ N)
    (hq : Shortage N τ M) (hu : τ ≤ 1) (hg : 0 < g) (hM : 1 ≤ M)
    (hc : Clearance N τ (c₁) (ord) (L₁))
    (hk : FreeSum.colours (FreeSum.depth N (c₁))^2 ≤ Q₀)
    (hd₀ : g/4 ≤ |board.rowDen hj|) (hR : 0 ≤ ((d₀).rows.D j X + Sensor.reserve N H/2)) (hi : Genuine board hj X H t)
    (hy : Bound (ν₀) 256 (fun z => stepDirection board hj X z t) (Real.exp (26*A)*H))
    (p : PT) :
    let δ := Real.exp (-κ*(dist p.1 p.2/(1/(ord:ℝ))))
    Bound (ν₀) 128 (fun z => v.greenForm p (board.rowTest hj.le z (stepDirection board hj X z t)))
      (2*(g*δ/N^10+g*δ*Y)*((Q₀)^6*((N^τ)⁻¹*(((d₀).rows.D j X + Sensor.reserve N H/2))/g)) +
        ((M₀)*(Real.exp (26*A)*H))*Real.exp (-((historyExponent m+62)*A))) := by
  intro δ
  have ht : StronglyMeasurable (fun z => stepDirection board hj X z t) :=
    outside_partial (stepDirection board hj X) (direction_meas board hj X) t
  exact independent_exterior board hj h hv hr h₁ hq hu hg hM hc hk hi.unit
    (fun i z => (-normalization A (rₓ) w.2.1.2.1 X)*rowValue board hj X t i z)
    (fun i z => (-normalization A (rₓ) w.2.1.2.1 X) • rowGradient board hj X t i z)
    (beams_primitive board hj X t hq.scale) (beams_budget board hj t hq.scale hi hc hg hR hd₀)
    (fun z => stepDirection board hj X z t) (outside_whirl_eq board hj X t) ht hy p


theorem shape_green_outside (hj : j < endIndex) (hn₀ : 64 ≤ N) (hm : M ≤ A)
    {v : View (ord) N τ} (hv : v.old = (board.site hj.le).S)
    (hb : board.RowBudget) (h₁ : Reading.report_bound.choose ≤ N)
    (hq : Shortage N τ M) (hθ : 0 ≤ τ) (hu : τ ≤ 1) (hg : 0 < g) (hM : 1 ≤ M)
    (hc : Clearance N τ (c₁) (ord) (L₁))
    (hk : FreeSum.colours (FreeSum.depth N (c₁))^2 ≤ Q₀)
    (hd₀ : g/4 ≤ |board.rowDen hj|) (hH : 0 ≤ H) (hD : (d₀).rows.D j X ≤ H)
    (hi : ∀ t, Genuine board hj X H t)
    (hy : ∀ t, Bound (ν₀) 256 (fun z => stepDirection board hj X z t) (Real.exp (26*A)*H))
    (ha : ∀ᵐ t ∂(volume : Measure UnitTorus), ∃ κ Y, board.Patterns hj v t g κ Y) :
    RemoteStep board hj X H := by
  letI := board.slice_pos hj
  have hn := zero_lt_one.trans_le hq.large
  have hn' := hq.large
  have hd := ((d₀).nonnegative X j hj.le).1
  have hold : v.old = (1/(ord:ℝ))^2 := by rw [hv,board.site_time,one_div,inv_order hj]
  have hres : 0 ≤ Sensor.reserve N H := by unfold Sensor.reserve; positivity
  have hR : 0 ≤ (d₀).rows.D j X + Sensor.reserve N H/2 := by positivity
  have hres' : Sensor.reserve N H ≤ H := by
    have hu' : N^(1/5000:ℝ)*N^(-1/8:ℝ) ≤ 1 := by
      rw [←Real.rpow_add hn]
      exact Real.rpow_le_one_of_one_le_of_nonpos hn' (by norm_num)
    unfold Sensor.reserve
    linarith only [mul_le_mul_of_nonneg_right hu' hH,hH]
  have hR' : (d₀).rows.D j X + Sensor.reserve N H/2 ≤ 2*H := by
    linarith only [hres',hD,hH]
  intro hp
  filter_upwards [ha] with t ht
  intro p hdist
  obtain ⟨κ,Y,h⟩ := ht
  have hY : Y ≤ Q₀ := by
    have hc' : 1 ≤ cellPrice N M := by
      exact one_le_pow₀ (by linarith only [abs_nonneg (M*Real.log N)] : (1:ℝ) ≤ 2*(|M*Real.log N|+1))
    have h₀' := (le_mul_of_one_le_left h.size hc').trans h.point_cost
    have h₂ : K₀ ≤ Q₀ := by
      unfold localCap FreeSum.allowance
      exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith only [hθ])
    linarith only [h₀',h₂,hq.low]
  have hr : 1/(ord:ℝ) = rad j := by rw [one_div,inv_order hj]
  have hw := shape_green_exterior board hj h hold hb h₁ hq hu hg hM hc hk hd₀ hR (hi t) (hy t) p
  have hd : M*Real.log N*(1/(ord:ℝ)) < dist p.1 p.2 := by rwa [hr]
  have hf := hw.mono (outside_fee hn₀ board.fit.low hm h.positive h.wide
    (by rw [hr];exact board.fit.pos hj.le) hd hθ hg hY hR hR' (historyExponent m))
  rw [hr] at hf
  have hpos := board.fit.pos hj.le
  rw [div_eq_inv_mul _ ((rad j)^6)]
  refine (hf.capped.mono_measure Measure.restrict_le_self).weighted (by positivity) ?_
  apply Eventually.of_forall
  intro z
  have he : v.old = (board.exactView hj hp).old := hv
  have heq : ∀ T, v.kernel T = (board.exactView hj hp).kernel T := by
    intro T
    have aux {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a = b) :
        physicalHeatSmoothedKernel ha T = physicalHeatSmoothedKernel hb T := by
      subst b
      rfl
    exact aux _ _ (congrArg (· / 16) he)
  change ‖((board.exactView hj hp).kernel _ p).re‖ ≤ _ * ‖v.greenForm p _‖
  rw [View.greenForm_apply,hr,heq,norm_mul,Real.norm_of_nonneg (pow_nonneg hpos.le 6),
    inv_mul_cancel_left₀ (pow_pos hpos 6).ne']


omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem outer_palette_square {τ c : ℝ} (ht : 0 < τ) (hc : 0 < c) :
    ∀ᶠ N in atTop, FreeSum.colours (FreeSum.depth N c)^2 ≤ FreeSum.allowance N τ := by
  filter_upwards [eventual_clearance (show 0 < τ/2 by positivity) hc] with N h
  let L := ⌈N^(τ/2/2)/3⌉₊
  have hp := h (L:=L) (Nat.le_ceil _) (le_refl (4*L))
  refine (pow_le_pow_left₀ (colours_nn _) hp.palette 2).trans_eq ?_
  unfold FreeSum.allowance
  rw [← Real.rpow_mul_natCast hp.positive.le]
  congr 1; push_cast; ring

theorem shape_remote_steps (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B M : ℝ)
    (hθ : 0 < τ) (hu : τ ≤ 1) (hM : 1 ≤ M) :
    ∀ᶠ N in atTop, ∀ {C J : ℝ} {w : Input} {F : ShapeGauges W φ ψ m B N} {r : Shape}
      (d : Board (F.pinned r) w N τ M) {j : ℕ} (hj : j < Tangent.Radii.count N N τ)
      {X : Bloc} {H : ℝ}, w ∈ Plate β J N → N/2 ≤ -w.1 → Regime C N τ →
      0 < w.2.1.2.1 → d.Calibrated hj.le → d.ShapeRetention → d.SafeCost →
      X ≠ 0 → 0 ≤ H → (shapeSensor d.room d.fit d.small (upperValue d)).rows.D j X ≤ H →
      ‖forward (Tangent.Radii.radius N N τ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*N)*H →
      |normalization N (Tangent.Radii.radius N N τ 0) w.2.1.2.1 X| ≤ Real.exp (8*N)*H →
      d.PointPatterns hj w.2.1.2.1 → RemoteStep d hj X H := by
  have hc : 0 < 256*(1+|M|) := by positivity
  filter_upwards [shape_coord_small (W:=W) (B:=B) φ ψ m,shortage M hθ,annular_powers hθ hc,
    eventual_clearance hθ hc,outer_palette_square hθ hc,
    (tendsto_rpow_atTop (show 0 < τ/128 by positivity)).eventually
      (eventually_ge_atTop normalPrice),eventually_ge_atTop (64:ℝ),
    eventually_ge_atTop normal256,eventually_ge_atTop Turn.stop,
    eventually_ge_atTop Reading.report_bound.choose,eventually_ge_atTop M]
      with N hb hq hp hwindow hk hw hn hσ hτ h₁ hMA
  intro C J w F r d j hj X H hP hL hr hg hcal hret hs hX hH hD hf hscl ha
  have hd : w.2.1.2.1/4 ≤ |d.rowDen hj| := by
    unfold rowDen
    rw [hcal.1]
    exact hcal.2.1.trans (neg_le_abs _)
  have hx : 1 ≤ w.2.1.2.1*N := by rw [mul_comm];exact d.origin_lower hP
  letI := d.slice_pos hj
  obtain ⟨v,hv,ha⟩ := ha
  have hrow : d.RowBudget := hb (r:=r) (s:=F.pinned r) d.room.self_of_nhds hL _
  exact shape_green_outside d hj hn hMA hv hrow h₁ hq hθ.le hu hg hM
    (hwindow hp.2.2.2.2.1 (d.slice_order hj)) hk hd hH hD
    (genuine d hX hret hs hj hn hH hf hq hw)
    (fun t => remote_step_256 d hX hj t hn hp.1 hH hscl hg hx hd hσ hτ) ha

end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end
