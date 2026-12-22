import PaperAlignment.ShapeSolveClear
import PaperAlignment.ShapeSolveInner
import PaperAlignment.ShapeSolveRelayProfile
import Critical.TangentSlotNearEarlyWindow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveEarlyWindowOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "cost₀" => m.cost (Gauge.grid (stage)) (⌊A⌋₊:ℝ) i
local notation "blend" => Critical.TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)
local notation "π₀" => coord (endLevel+1)
local notation "H₀" => UnitTorusL2
open scoped ContinuousMap
local instance solveEarlyWindowSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solveEarlyWindowBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Shot.Thermal Shot.Backheat
open scoped Classical

open Shot
local notation "Z₀" => (ℕ → Ω)
theorem relay_profile_lag (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (τ : ℝ) :
    ∃ o : ℕ, 1 ≤ o ∧ ∀ M : ℝ, ∀ᶠ N in atTop, ∀ {A C J : ℝ} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {w : Input}
    (d : Board (F.pinned r₀) w N τ M), w ∈ Plate β J A →
    ∀ {j l : ℕ} (hj : j < Tangent.Radii.count N A τ), j ≤ pdepth τ 32 →
      l ∈ Set.Icc (level (F.pinned r₀) N τ j) (level (F.pinned r₀) N τ (j+1)) →
    ∀ {t : ℝ}, t ∈ F.grid.arc l → t ≤ Real.log (Tangent.Radii.radius N A τ (j+1)) →
      d.SafeCost → (∀ i < j+1, ∀ hi : i ≤ Tangent.Radii.count N A τ, d.Calibrated hi) →
    ∀ (h : Regime C N τ) (hg : 0 < w.2.1.2.1)
      (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ} {Y : MatrixData}, |a| ≤ A → |b| ≤ A → ‖Y‖ ≤ A →
    ∀ x : Bloc,
      let z := h.geometry d.fit hg hq
      let p := z.budget h.ready
      let X := Match.ShapeSolve.test p a b Y x
      let H := p.W j*(Readings.size z.size x + peak p
        ((shapeSensor d.room d.fit d.small (upperValue d)).rows.series X))
      F.grid.t (l+1) ≤ 2*(Real.exp t)^2 ∧
      (∀ y, ‖(d.room.self_of_nhds.stage l).V y‖ ≤ A^o/(Real.exp t)^2) ∧
      H+‖kinetic (forward (Tangent.Radii.radius N A τ 0) w.2.1.2.1 X).2.1‖ ≤ A^o*H ∧
      Even.Capped ((Seed.product P : Measure (ℕ → Ω)).restrict (d.room.self_of_nhds.safe l)) 128
        (totalMotion d (lagged hj) X l) (A^o*H/(Real.exp t)^2) := by
  let r := 4*(pdepth τ 32+2)+5
  let b₀ := r+1
  obtain ⟨d',h₀'⟩ := ShapeGauges.relay_supply W φ ψ m hB hp b₀ τ
  let o := (b₀+1)*5+4+1+d'+b₀+1
  refine ⟨o,by unfold o;omega,?_⟩
  intro M
  obtain ⟨N₀,h₀''⟩ := eventually_atTop.1 (h₀' M)
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop q.setup.potential,
    eventually_ge_atTop (Room.startFactor B),eventually_ge_atTop (2:ℝ)]
    with N hn hq' hF ha A C J F r₀ w d hw j l hj hj' hl t ht hu hs hc h hg hq a b Y ha' hb hy x z p X H
  let s := F.pinned r₀
  have hn' := d.fit.low
  have hA := s.pos
  have hA' := ha.trans hn'
  have h₁ : 1 ≤ A := by linarith only [hA']
  have ht₀ := s.startTime_pos
  have ht' := Real.exp_pos t
  have hl' := hl.2.trans_lt (d.level_open hj)
  have he := (d.nearFace_range h hj hl.1 hl' ht hu (hF.trans hn')).2
  rw [nearFace,if_pos hj'] at he
  change s.grid.t l ≤ A^r*s.grid.t 0 at he
  have hll : 1+q.setup.g ≤ 2 := by linarith only [q.setup.step,q.setup.small]
  have hlow : s.grid.t l ≤ (Real.exp t)^2 := by
    have hh := (s.grid.onArc hl'.le ht).before
    change s.grid.t l ≤ RealAxis.HeatSymbol.time (-t) at hh
    rwa [RealAxis.HeatSymbol.time,neg_neg] at hh
  have hleft := (s.grid.step l hl').2
  have hframe : (1+q.setup.g)*s.grid.t l ≤ A^b₀ * s.grid.t 0 :=
    (mul_le_mul (hll.trans hA') he (s.grid.pos _).le hA.le).trans_eq (by
      unfold b₀; rw [pow_succ' A r, mul_assoc])
  have hv := hleft.trans hframe
  have ht₁ : (Real.exp t)^2 ≤ A^b₀*s.startTime := by
    have hu' := pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ht.2) 2
    change Real.exp t^2 ≤ Real.exp (s.grid.logPoint (l+1))^2 at hu'
    rw [Mesh.logPoint,min_eq_left hl',Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _)),
      Real.sq_sqrt (s.grid.pos _).le] at hu'
    simpa only [s.grid.start] using hu'.trans hv
  obtain ⟨hfed,hinput,hK⟩ := h₀'' A (hn.trans hn') d hw hj hl.1 hl' hv hs hc h hg hq ha' hb hy x
    ((Nat.sub_le j 1).trans (Nat.le_succ j))
  have hh : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hK) (by positivity)
  refine ⟨hleft.trans (mul_le_mul hll hlow (s.grid.pos _).le (by norm_num)),?_,?_,?_⟩
  · intro y
    refine ((d.room.self_of_nhds).bounded hl'.le y).trans ?_
    rw [div_le_div_iff₀ ht₀ (by positivity)]
    refine (mul_le_mul (hq'.trans hn') ht₁ (by positivity) hA.le).trans ?_
    rw [←mul_assoc,←pow_succ']
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ (by unfold o;omega)) ht₀.le
  · have hb₀ : d'+1 ≤ o := by unfold o;omega
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ hb₀) hh)
    rw [pow_succ',mul_assoc]
    have hm := le_mul_of_one_le_left hh (one_le_pow₀ (n:=d') h₁)
    exact (add_le_add hm hK).trans ((two_mul _).symm.le.trans
      (mul_le_mul_of_nonneg_right hA' (by positivity)))
  have hb' : Even.Capped ν₀ 128 (totalMotion d (lagged hj) X l)
      (A^d'*H/s.startTime+A^d'*H/s.startTime) := by
    obtain ⟨U,hU,hU'⟩ := hinput.add hfed (by decide)
    exact ⟨U,hU.limit (by decide),hU'⟩
  have hb₀ := hb'.mono_measure
    (Measure.restrict_le_self (s:=d.room.self_of_nhds.safe l))
  rw [←two_mul, ←mul_div_assoc,←mul_assoc 2] at hb₀
  refine hb₀.mono ?_
  rw [div_le_div_iff₀ ht₀ (by positivity)]
  have he' : d'+b₀+1 ≤ o := by unfold o;omega
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA'
    (pow_nonneg hA.le d')) hh) ht₁ (by positivity) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ he') hh) ht₀.le)
  rw [pow_succ',pow_add]
  ring



theorem early_window (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (b : InitialLenses q) (hτ : 0 < τ) (M D : ℝ) :
    ∀ᶠ N in atTop, ∀ {A J F' C ρ : ℝ} {w : Input} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape}
      (board : Board (F.pinned r₀) w N τ M), w ∈ Plate β J A →
      1 ≤ w.2.1.2.1*A → 1 ≤ F' → nearThreshold m (TwoLoop.Return.FinitePart.segment φ ψ r₀.val r₀.property) M ≤ F' → ρ ≤ b.γ/4 →
      ∀ {j : ℕ}, ∀ hj : j < Tangent.Radii.count N A τ,
      j ≤ pdepth τ 32 →
      board.SafeCost → (∀ i < j+1, ∀ hi : i ≤ Tangent.Radii.count N A τ, board.Calibrated hi) →
      ∀ (h : Regime C N τ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64) {u v : ℝ} {Y : MatrixData}, |u| ≤ A → |v| ≤ A → ‖Y‖ ≤ A →
      ∀ x : Bloc,
        let z := h.geometry board.fit hg hq
        let p := z.budget h.ready
        let X := Match.ShapeSolve.test p u v Y x
        let H := p.W j*(Readings.size z.size x + peak p
          ((shapeSensor board.room board.fit board.small (upperValue board)).rows.series X))
        0 < H → SilentTests board X hj w.2.1.2.1 H ρ F' D := by
  obtain ⟨o,ho,hprofile⟩ := relay_profile_lag W φ ψ m hB hp τ
  have he := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3:ℝ) (1/100) (by norm_num)
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    (he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1)))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop b.C,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (half_pos hτ)).eventually (eventually_ge_atTop (max 20000000 b.C)),
    eventually_ge_atTop (2*(max φ.radius ψ.radius)),eventually_ge_atTop m.d.φ.radius,
    eventually_ge_atTop m.dependency,eventually_ge_atTop (Real.exp 2 * (8*(2+1+B+1))),
    eventually_ge_atTop (2*D),eventually_ge_atTop (200*Real.pi),
    early_spend hτ b.pos o,hprofile M]
    with N hn₀ hn₁ hn hN hφ hm ha hB' hD hπ hc ha₀ A J F' C ρ w F r₀ board hw
      hg' hF hF' hρ j hj hj' hs₀ hc₀ h hg hq u v Y h₁ h₂ h₃ x z p₀ X H hH
  intro l hl t hx hu hl₁ p _
  have hn' := board.fit.low
  have hl' := hl.2.trans_lt (board.level_open hj)
  obtain ⟨hb,hV,hv,hT⟩ := ha₀ board hw hj hj' hl hx hu.2 hs₀ hc₀ h hg hq h₁ h₂ h₃ x
  have hA := hn.trans hn'
  have ha' := (F.pinned r₀).pos
  have hd' : D*A*Real.exp t ≤ A^3*Real.exp t/2 := by
    have hh := mul_le_mul_of_nonneg_right (hD.trans hn') ha'.le
    have hh' : 2*(D*A) ≤ A^3 := by
      linarith only [hh,pow_le_pow_right₀ hA (by decide : 2 ≤ 3)]
    linarith only [mul_le_mul_of_nonneg_right hh' (Real.exp_pos t).le]
  have hsmall : Alarm.Thermal.Slender t := by
    have hs' := hu.2.trans (board.radius_upper hj)
    have hπ' := hπ.trans hn'
    refine ⟨Real.exp_le_one_iff.mpr (by linarith only [hs',ha']),?_⟩
    rw [←le_div_iff₀ (Real.exp_pos t),one_div,←Real.exp_neg]
    linarith only [hπ',hs',Real.add_one_le_exp (-t)]
  have hAt : A^3*Real.exp t ≤ 1 := by
    have hh := h₀' A (hn₀.trans hn')
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,
      show -(1/100)*A = -A/100 by ring] at hh
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hu.2.trans (board.radius_upper hj)))
      (pow_nonneg ha'.le _)).trans hh
  let V := kept board (lagged hj) X hl₁ hx p
  let Q := board.calm (nearFace (F.pinned r₀) N τ j) l p.1 t
  let pay := insertionRate N*w.2.1.2.1^2*H/(radiusTime t)^3/8
  have prove (R : ℝ) (hz : Cubic.Warm.zone N F' τ (radiusTime t) ≤ R)
      (hr' : R < D*A*Real.exp t) :
      (2*R ≤ dist p.1 p.2 → Capped ((Seed.product P : Measure (ℕ → Ω)).restrict Q) 4 V
        (pay*Cubic.Warm.loss N ρ F' (radiusTime t) R)) ∧
      Capped ((twins W (testing R p.1)).restrict (Q ×ˢ Q)) 4 (fun z => V z.1 - V z.2)
        (pay*Cubic.Warm.loss N ρ F' (radiusTime t) R/4) := by
    have hR := narrow_zone hτ (Real.exp_pos t) hn hF hz
    have hR' : R ≤ A^3*Real.exp t := by linarith only [hR,Real.exp_pos t,hr',hd']
    have hv₀ : max 20000000 b.C ≤ R/Real.exp t := by
      rw [Cubic.Warm.zone,radiusTime,Real.sqrt_sq (Real.exp_pos t).le] at hz
      have hn₀' := zero_lt_one.trans_le hn
      refine hN.trans ((le_add_of_nonneg_right (Real.log_nonneg hn)).trans ?_)
      exact (le_mul_of_one_le_left
        (add_nonneg (Real.rpow_nonneg hn₀'.le _) (Real.log_nonneg hn)) hF).trans
        ((le_div_iff₀ (Real.exp_pos t)).mpr hz)
    have hR₀ := (le_div_iff₀ (Real.exp_pos t)).mp (max_le_iff.mp hv₀).1
    have he' := near_clear board h hτ (Nat.sub_le j 1) X hw hj hl.1 hl' hu.1 hx hF'
      hz hR' ((hB'.trans hn').trans (le_self_pow₀ hA (by decide : (2:ℕ) ≠ 0)))
      (hφ.trans hn') (hm.trans hn') (ha.trans hn') p.1
    have hL : b.C ≤ A^o := (hn₁.trans hn').trans (le_self_pow₀ hA (Nat.ne_of_gt ho))
    obtain ⟨hz₁,hz₂⟩ := early_apply board b (lagged hj) X hl' hx hsmall p Q
      (board.calm_measured _ hl₁ _ _) (fun _ hz => hz.1) hR₀ (hR'.trans hAt)
      (max_le_iff.mp hv₀).2 hb (one_le_pow₀ hA) hL hH hV hv hT
      (he'.mono fun _ hz h₁' h₂' => hz h₁'.1 h₂'.1 h₁'.2 h₂'.2)
    have hcost := hc hn hn' board.fit.high hg' hH.le (Real.exp_pos t) hF hρ hz
    refine ⟨fun hxy => (hz₁ hxy).mono ?_,hz₂.mono ?_⟩
    · have hpos := (hz₁ hxy).pos
      unfold initialError at hpos ⊢
      unfold pay radiusTime
      linarith only [hpos,hcost]
    change _ ≤ insertionRate N*w.2.1.2.1^2*H/(Real.exp t^2)^3/8*
      Cubic.Warm.loss N ρ F' (Real.exp t^2) R/4
    unfold initialError
    linarith only [hcost]
  exact ⟨fun R hz hr' => (prove R hz hr').1,fun R hz hr' => (prove R hz hr').2⟩



end ShapeGauges
end Critical.Shield.Method.Vary
end
