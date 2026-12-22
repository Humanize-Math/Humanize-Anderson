import Critical.TransitArcTurnRow
import Critical.TangentDuoMass

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoKineticFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}


open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData

namespace Room

variable (h : g.Room (-M,x,0)) (hw : ∀ᶠ u in 𝓝 (-M,x,(0:State)), g.Room u)


open Cubic.Feed (Low Covariances tangentSize pairSize)
open LinearFlow.Meter (metricSymbol)

local notation "endTime" => -β*M


variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual
variable {f d₀ : ℝ} {e : State}



open Cubic.Feed (packet limitAt contrastPath relativeJumps Wide)
local notation "dir" => TwoLoop.Return.Difference.direction


open Cubic.Feed (cubicGap)

variable {h}

include hw in
theorem JumpTests.range_third
    (d : h.JumpTests e (Tangent.Radii.radius N M θ 0) y N σ f d₀)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (he : EvidenceLift W φ m B J R f d₀ N) (hs : 0 < σ)
    (hy : y ≤ -(2*β)*M) (q₀ : g.Shot y)
    (hn₀ : Wide N) (hf : FoldLift W φ m B J R f d₀ N)
    (hm : MovingProbes m) (he₁ : Cubic.Feed.Early β M) (hy₀ : Real.log (Tangent.Radii.radius N M θ 0) ≤ y) (q₁ : g.Shot (endTime)) :
    h.ThirdTests e (Tangent.Radii.radius N M θ 0) y N σ f d₀ := by
  let t := Tangent.Radii.radius N M θ 0
  let X := readingVelocity t x.2.1 e
  have hr : -M ≤ Real.log t := duo_start p hn
  have ht : Real.log t < endTime := (first_early p).trans_lt
    (by linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.pos])
  have hg : 0 < x.2.1 := h.data.g_positive.trans_eq (values h.pos x h.inside).2.1
  have hv : forward t x.2.1 X = (0,e,0) := reading_forward (p.pos (Nat.zero_le _)) hg e
  let r := Real.log t

  have hy' : y < endTime := hy.trans_lt (mul_lt_mul_of_pos_right
    (by linarith only [q.beta]) g.pos)
  have hk := g.grid.first_le (hy'.le.trans q₁.arc.2)
  have hstart : r ≤ y := hy₀
  let i := g.grid.firstFace r
  let j := g.grid.firstFace y
  let V := h.records t X
  have he' : Cubic.Feed.Each g.grid.logPoint i j r y (fun n z =>
      Evidence law₀ (V n z) (radiusTime z) N σ ∧ FoldData law₀ (V n z) (radiusTime z) N σ) := by
    intro n hn' z hz hu
    have hc := hn'.2.trans hk
    obtain ⟨hl,_⟩ := duo_face g hr ht hc
    have hw₁ : z ∈ Ico r (endTime) := ⟨hu.1,hu.2.trans_lt hy'⟩
    have hu₀ : h.DuoProbe hl.le hz (forward t x.2.1 X) N σ f d₀ := by
      rw [hv]
      exact d.1 n ⟨hn'.1,hc⟩ hl hz hw₁
    exact ⟨he p hi hx h hw hs.le t X hl hz (hr.trans hu.1) hw₁.2 hu₀,
      hf p hi hx h hw hs.le t X hl hz (hr.trans hu.1) hw₁.2 hu₀⟩
  have hp : Cubic.Feed.Each g.grid.logPoint i j r y (fun n z =>
      Cubic.Feed.triplePieces law₀ (V n z) (radiusTime z) N σ) :=
    fun n hₙ z hz hu => (he' n hₙ z hz hu).2.pieces hn₀ hs.le
  have hb₀ : Cubic.Feed.Each g.grid.logPoint i j r y (fun n z =>
      Cubic.Balanced law₀ (V n z)) :=
    fun n hₙ z hz _ => h.records_balanced hm t X (hₙ.2.trans q₀.bound) hz
  have hv₀ := Cubic.Feed.advance_third (a:=Readout.reference h.data) hn₀ hs
    g.grid.logPoint_mono (g.scheduled p hb (Nat.zero_le _)).arc
    (g.grid.first_le (hstart.trans q₀.arc.2)) hstart hp hb₀
    (fun n hₙ z hz _ k l j' => Cubic.Feed.variation_actual
      (h.active (hₙ.2.trans q₀.bound) hz) (h.safe_meas (hₙ.2.trans q₀.bound))
      (h.finite_jet hw (hₙ.2.trans q₀.bound) (forward t x.2.1 X)) k l j') d.2.2
  refine ⟨d.1,?_,d.2.1,?_⟩
  · intro p' q' l
    have hz : r ∈ g.grid.arc i := (g.scheduled p hb (Nat.zero_le _)).arc
    have hu := (he' i ⟨le_rfl,g.grid.first_le (hstart.trans q₀.arc.2)⟩ r hz ⟨le_rfl,hstart⟩).1
    have hsmall := (he₁.small r (hstart.trans hy'.le)).trans
      (one_div_le_one_div_of_le (zero_lt_one.trans p.positive) p.low)
    exact hu.first (hn₀.reach_one (Alarm.Mass.pos r) hsmall).2 hn₀ hs.le
      (TwoLoop.Return.Difference.direction_bound p' q') (Readout.reference h.data) l
  intro n hn' z hz hu i' j' l
  have hh := hn'.2.trans q₀.bound
  obtain ⟨he₀,Y,hY,hv₁,hc,hμ⟩ := he' n hn' z hz hu
  have hsmall := (he₁.small z (hu.2.trans hy'.le)).trans
    (one_div_le_one_div_of_le (zero_lt_one.trans p.positive) p.low)
  have hl : Low (dir i' j') := TwoLoop.Return.Difference.direction_bound _ _
  have hx₀ := he₀.trace (hn₀.reach_one (Alarm.Mass.pos z) hsmall).2 hn₀ hs.le hl
  have hs₀ : Cubic.Feed.Loops law₀ (Readout.reference h.data) z (V n) :=
    Cubic.Feed.loops_of_active (h.active hh hz) (h.safe_meas hh)
      (h.finite_jet hw hh (forward t x.2.1 X)) (hb₀ n hn' z hz hu)
  exact Cubic.Feed.reflected_cubic hs₀ hn₀ hs hsmall hY hv₁ hc hμ
    (fun k l j' => hv₀ k l j' n hn' z hz hu) hl hx₀ l

end Room
variable {hu : β ≤ 1/100000000} {b₀ : ℝ} {e : State}
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "endTime" => -β*M

/-- Kinetic comparison on the part of the actual path beginning at the
first rounded radius. The target need not be beyond the early mesh. -/
theorem Room.PathProbes.axis_row {h : g.Room (-M,b r,0)}
    (d : h.PathProbes (arcDirection b r l (σ • L)) (Tangent.Radii.radius N M θ 0) N σ b₀ C)
    (p₁ : Fit N M θ)
    (he : BackLaw W φ m B b₀ C M)
    (hi : MeanPath.Interior (g.sample (b r)) P R u) (hx : Trajectory.Body.Safe β J M (b r))
    (fr : g.FreeLevel (b r)) (q₀ : g.Shot y) (hy : y ≤ -(2*β)*M)
    (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hm : cellMassSpeed M N J σ b r)
    (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hj : J ≤ M) (hM : 800 ≤ M)
    (ho : OriginAtBase W φ m B J N hu) (hmove : MovingProbes m)
    (hn : Cubic.Feed.Wide N) (het : Cubic.Feed.Early β M) (hms : MassSwitchLaw W φ m B M)
    (hy₀ : Real.log (Tangent.Radii.radius N M θ 0) ≤ y) (ht : y ≤ 0) (hj₀ : 0 ≤ J)
    (hd : δ < 1/200) (hk : 64*(J+40) ≤ Tangent.Origin.root N)
    (h₀ : OrdinaryLaw W φ m B J R N) (he₀ : Cubic.Feed.Early (β/4) M)
    (hR : 0 ≤ R) (hN : 320*R ≤ Tangent.Origin.root N)
    (hc : g.TerminalControl (b r) (arcDirection b r l (σ • L)) (Real.exp (β/2*M)*σ))
    (hfl : ReflectedLaw W φ m B N) (hd₀ : 0 ≤ δ)
    (hlift : EvidenceLift W φ m B J R b₀ C N)
    (hfold : FoldLift W φ m B J R b₀ C N)
    (hang : AngleLaw W φ m B J R N) (hlog : 100 ≤ Real.log N)
    (htp : TurnPrices W φ m B J R b₀ C N) (htl : TurnLaw W φ m B b₀ C M)
    (hb₀ : 0 < b₀) :
    h.RowBalance q₀ fr.around (arcDirection b r l (σ • L)) L σ (N^(-(2*δ))) := by
  let t := Tangent.Radii.radius N M θ 0
  let v := arcDirection b r l (σ • L)
  let X := readingVelocity t (b r).2.1 v
  have hh : h.data.g = (b r).2.1 := (values h.pos (b r) h.inside).2.1
  have hg : 0 < (b r).2.1 := h.data.g_positive.trans_eq hh
  have hg' : ‖(b r).2.1‖ ≤ 1 := by
    have hu := (h.plate_strength (plate_at_base hx) p₁).2.1
    rw [hh] at hu
    have hu' := hu.trans ((div_le_one g.pos).mpr (by linarith only [hM]))
    rw [Real.norm_eq_abs,abs_of_pos hg]
    nlinarith only [hu',sq_nonneg ((b r).2.1-1)]
  have he' : M ≤ Real.exp M := by linarith only [Real.add_one_le_exp M]
  obtain ⟨D₁,hD,h₁,h₂⟩ := he
  have hv : forward t (b r).2.1 X = (0,v,0) := reading_forward (p₁.pos (Nat.zero_le _)) hg v
  have hsp := jet_speed p₁ hm hs hL hl (hj.trans he') (hM.trans he')
  have hy' : y ≤ endTime := hy.trans (mul_le_mul_of_nonneg_right
    (by linarith only [q.beta]) g.pos.le)
  have q₁ : g.Shot (endTime) := g.strip_shot ((duo_start p₁ hlog).trans (hy₀.trans hy')) le_rfl
  have hfe : Cubic.Feed.fees g.grid.logPoint (h.massSignal t X)
      (g.grid.firstFace (Real.log t)) (g.grid.firstFace (endTime)) ≤ σ/N := by
    refine h₂ h X hi hx fr q₁ le_rfl hg' p₁.positive.le p₁.low hs.le ?_ ?_
    · rw [hv]
      exact hsp
    intro n hn hₙ
    rw [hv]
    exact hD h hₙ fr.around hg' hs.le hsp (d.2 n hn hₙ)
  let p := g.scheduled p₁ hu (Nat.zero_le _)
  have hr : -3*N ≤ Real.log t := (Real.le_log_iff_exp_le (p₁.pos (Nat.zero_le _))).mpr p₁.origin.1
  have hjm : Cubic.jumps g.grid.logPoint (h.kineticTrace t X)
      (g.grid.firstFace (Real.log t)) (g.grid.firstFace y) ≤ driftScale N σ := by
    refine h₁ h X hi hx fr q₀ hy' hg' p₁.positive.le p₁.low hs.le ?_ ?_
    · rw [hv]
      exact hsp
    intro n hn hₙ
    rw [hv]
    exact hD h hₙ fr.around hg' hs.le hsp (d.2 n
      ⟨hn.1,hn.2.trans_le (g.grid.first_le (hy'.trans q₁.arc.2))⟩ hₙ)
  have hJ : ‖σ • L‖ ≤ σ := by
    rw [_root_.norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact mul_le_of_le_one_right hs.le hL
  have hstart := ho.stability hi hx fr h p₁ hs hL hm hl hj₀ hd hk
  have ht₀ := p₁.pos (Nat.zero_le _)
  have hcv := d.jumps fr.around p₁ hlog hu hi hx hlift hs hy q₀ hn htp htl fr hb₀ hg' hsp het q₁
  have h₃ := hcv.range_third fr.around p₁ hlog hu hi hx hlift hs hy q₀ hn hfold hmove het hy₀ q₁
  have h₂' := h₃.layers fr.around p₁ hlog hu hi hx hlift hs hy q₀ hn hang q₁
  have h₁' := h₂'.tests fr.around p₁ hlog hu hi hx hlift hs hmove hy q₀ hn he₀ het hR hN hc h₀ q₁ hfe
  have htests := h₁'.tests fr.around p₁ hlog hu hi hx (by
    intro M' θ' g' x' u' σ' fit int safe w hw hσ a X' j' hj' y' ht' hl' hr' hz'
    obtain ⟨Y,hY,hv',_,hp',_⟩ := hlift fit int safe w hw hσ a X' hj' ht' hl' hr' hz'
    exact Cubic.Warm.zero_test hY hv' (hp'.trans (mul_le_mul_of_nonneg_left
      (hn.duo hσ) (Alarm.Mass.pos y').le))) hs hmove hfl hy q₀
  exact ⟨t,ht₀,htests.compare fr.around h₀ hmove p₁ hi hx hy q₁ hn he₀ hR hN hs.le ht₀ hc
    hJ hfl het hfe p q₀ hr hy₀ ht hd hd₀ hms hjm hstart⟩


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem Room.RowBalance.kinetic_small {h : g.Room (-M,x,0)}
    {p : g.Shot y} {hw : ∀ᶠ u in 𝓝 (-M,x,(0:State)), g.Room u}
    {ε s₀ : ℝ} (hb : h.RowBalance p hw e L σ ε)
    (ht : 0 < s₀) (hL : ‖L‖ ≤ 1) (hs : 0 ≤ σ) (hε : ε ≤ 1) :
    ‖p.kineticRow h hw s₀ (readingVelocity s₀ x.2.1 e)‖ ≤ 2*σ := by
  obtain ⟨t,hp,he⟩ := hb
  rw [← h.terminal_row p hw ht,h.terminal_row p hw hp]
  have hv : ‖σ • L‖ ≤ σ := by
    rw [_root_.norm_smul,Real.norm_of_nonneg hs]
    exact mul_le_of_le_one_right hs hL
  have hx := norm_add_le (p.kineticRow h hw t (readingVelocity t x.2.1 e) - σ • L) (σ • L)
  rw [sub_add_cancel] at hx
  linarith only [hx,he,hv,hs,mul_le_mul_of_nonneg_right hε hs]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem axis_radius_range (p : Fit N M θ) (hr : Regime C N θ)
    (hb : β ≤ 1/100000000) (hi : i ≤ Tangent.Radii.count N M θ) :
    Real.log (Tangent.Radii.radius N M θ i) ∈
      Icc (Real.log (Tangent.Radii.radius N M θ 0)) (-(2*β)*M) := by
  have hm : 0 < M := zero_lt_one.trans (p.positive.trans_le p.low)
  constructor
  · induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have hj : i < Tangent.Radii.count N M θ := hi
      have ht := p.pos hj.le
      exact (ih hj.le).trans (Real.log_le_log ht ((one_le_div ht).mp
        ((by norm_num : (1:ℝ) ≤ 16).trans (hr.bounds p hj).1)))
  · refine (Real.log_le_iff_le_exp (p.pos hi)).mpr ((p.brackets hi).2.trans
      (Real.exp_le_exp.mpr ?_))
    unfold Tangent.Radii.phase
    linarith only [mul_le_mul_of_nonneg_right hb hm.le,hm,
      mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi)) p.width.le]

local notation "endIndex" => Tangent.Radii.count N M θ
local notation "r₀" => Tangent.Radii.radius N M θ 0
theorem Board.early_kinetic (d : Board g (-M,x,0) N θ M₀)
    {p : Tangent.Budget} (hj : p.J = endIndex) (hp : 1 ≤ p.C)
    (hr : Regime C N θ) (hs : 0 ≤ σ) (hL : ‖L‖ ≤ 1)
    (hC : 100*p.C ≤ N^(1/50:ℝ)) (hd : 0 ≤ δ)
    (hf : ∀ {y : ℝ} (s₀ : g.Shot y), Real.log (r₀) ≤ y → y ≤ -(2*β)*M →
      d.room.self_of_nhds.RowBalance s₀ d.room e L σ (N^(-(2*δ)))) :
    ∀ i < p.J, ‖d.physicalReadings.z (i+1) (readingVelocity (r₀) x.2.1 e)‖ ≤
      4*p.slack (N^(1/50:ℝ)*σ) := by
  rw [hj]
  intro i hi
  have hr' := axis_radius_range d.fit hr d.small (Nat.succ_le_of_lt hi)
  have he := (hf (g.scheduled d.fit d.small (Nat.succ_le_of_lt hi)) hr'.1 hr'.2).kinetic_small
    (d.fit.pos (Nat.zero_le _)) hL hs (Real.rpow_le_one_of_one_le_of_nonpos
      d.fit.positive.le (by linarith only [hd]))
  have hv := axis_slack p hp (zero_le_one.trans d.fit.positive.le)
    (H:=1) (by rwa [mul_one]) hs
  simp only [physicalReadings,measurements,min_eq_left (Nat.succ_le_of_lt hi)]
  exact he.trans (by linarith only [hv])

end Gauge
end Critical.Shield.Method.Vary
