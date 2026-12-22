import Critical.TangentDuoPanelChart



noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance routePanelRecordedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



variable {D₀ : ℝ}

section Recorded
namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
open Room
open Shot Shot.Backheat Tangent Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {i l n f o a b : ℕ} {u σ H η : ℝ} {μ : Measure (ℕ → Ω)}
  {h : s.Room w} {E : Set (ℕ → Ω)} {T : (ℕ → Ω) → Op}
local notation "touching" => fun x => h.frozen_touch l x \ E
local notation "record_time" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)

variable {c ε D κ b₀ : ℝ} {v : Input} {U : (ℕ → Ω) → Op} {k : ℕ}
local notation "E₀" => Real.exp (c*A)*H
local notation "entryOrder" => Board.order (window) (raise)

/-- Only restricted, physical, trial bounds enter the earlier-point
estimate. No separate unweighted bound on the matrix drift is used. -/
def RecordedTickets (p : FlatBoard h θ D₀) {l : ℕ} (hl : l < s.grid.k) (f n a : ℕ)
    (u c H σ : ℝ) (μ : Measure (ℕ → Ω)) (E : Set (ℕ → Ω))
    (v : Input) (U : (ℕ → Ω) → Op) :=
  ∀ i, ∀ hi : i < l, p.recorded i → A^f*s.grid.t (i+1) ≤ (s.grid.t (l+1)) → (s.grid.t (l+1)) ≤ A^(f+2+2*(4*n))*s.grid.t (i+1) →
    ∃ V : (ℕ → Ω) → ℕ → Op,
      (∀ᵐ z ∂μ, h.FrozenFollows z v (V z) i l) ∧
      FrozenCoarse (P:=P) i l μ V σ (Real.exp (c*A)*H) ∧
      h.frozenStamped (hi.trans hl) l a (Board.order (f+2+2*(4*n)) (((f+2+2*(4*n))+2)*(6*n+7))) u H σ μ E v V ∧
      frozenHistory s l a (Board.order (f+2+2*(4*n)) (((f+2+2*(4*n))+2)*(6*n+7))) u H μ E (h.frozenCurrent l σ U V)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem recorded_choices_bound [IsFiniteMeasure μ] (p : FlatBoard h θ D₀)
    (hg : 20 ≤ Real.log A) (hθ : θ ≤ 1/5000000000) (hn : 0 < n)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (ha : s.Account (Real.exp (2*A))) (hm : ((s.grid.k:ℝ)+1)*2 ≤ Real.exp (2*A))
    (hμ : μ ≤ ν₀) (hs : 0 < σ) (hh : 0 ≤ H) (hv : σ*‖kinetic v.2.1‖ ≤ (E₀))
    (hl : l < s.grid.k) (hk : l ≤ k) (hf : 1 ≤ f)
    (ht : A^(window)*s.grid.t 0 ≤ (record_time)) (he : 0 ≤ ε) (hb : 0 ≤ b₀)
    (hp : FrozenWindow s (window) n b₀ K η C ε D κ o)
    (hE : MeasurableSet E)
    (hc : ∀ᵐ z ∂μ, z ∉ E →
      Cloud.CompactPast s.grid (fun r => h.frozenMask r z) k n (window) A)
    (hd : h.FrozenDiscount l a (entryOrder) u)
    (hdata : p.RecordedTickets hl f n a u c H σ μ E v U) :
    Guard μ (touching)
      (fun z x => σ*‖h.frozenVectorRate l z v (U z) x‖)
      (((2*n+1 : ℕ):ℝ)*Board.loss (window) (raise) (entryOrder) A c η H) := by
  obtain ⟨pick,hi,hrec,hbnd,hch⟩ := p.recorded_options hg hθ hn hf hB ht hl hk he hb hp
  choose V hV hF hT hG using fun r => hdata (pick r) (hi r) (hrec r) (hbnd r).1 (hbnd r).2
  choose Z hZ hg using fun r => frozen_ticket ha hm hμ hs hh hv hl (hi r)
    (hF r) (raise) η hE hd (hT r) (hG r) (hbnd r).2
  obtain ⟨Y,hY,hy,hb',hc',hm'⟩ := Guard.choose hg
  rw [Fintype.card_fin] at hc'
  refine ⟨Y,hY,hy,hb',hc',?_⟩
  filter_upwards [hc,ae_all_iff.mpr hV,ae_all_iff.mpr hZ,hm'] with z hz hz' hz'' hzx
  intro x hx
  obtain ⟨r,hr⟩ := hch z (hz hx.2) x
  have hu := hr v (U z) (V r z) hs.le (hz' r) (hz'' r)
  rw [mul_assoc (A^(raise)),←mul_add (A^(raise))] at hu
  exact hu.trans (hzx x hx r)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem recorded_prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) {χ : ℝ}
    (hχ : 0 < χ) (a : ℕ) (n : ℕ) (hn : 0 < n) (hf : 1 ≤ f) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {l k : ℕ}
    {v : Input} {U : (ℕ → Ω) → Op} {σ c H u : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]
    {η b₀ ε D κ K C : ℝ} {o : ℕ} {E : Set (ℕ → Ω)} {h : s.Room w}
    {θ D₀ : ℝ} (p₁ : FlatBoard h θ D₀), θ ≤ 1/5000000000 → ∀ (hl : l < k) (hk : k ≤ s.grid.k),
    μ ≤ ν₀ → 0 < σ → 0 ≤ H → σ*‖kinetic v.2.1‖ ≤ Real.exp (c*A)*H →
    A^(f+2+2*(4*n))*s.grid.t 0 ≤ s.grid.t (l+1) → 0 ≤ ε → 0 ≤ b₀ → c+26 ≤ η →
    FrozenWindow s (f+2+2*(4*n)) n b₀ K η C ε D κ o →
    MeasurableSet E → (∀ᵐ z ∂μ, z ∉ E →
      Cloud.CompactPast s.grid (fun r => h.frozenMask r z) k n (f+2+2*(4*n)) A) →
    h.FrozenCells k χ (256*((u+1)+2)) → s.buffer ≤ χ*Real.sqrt (s.grid.t (l+1)) →
    p₁.RecordedTickets (hl.trans_le hk) f n (a+Even.offsetDegree χ A) u c H σ μ E v U →
    Guard μ (fun x => h.frozen_touch l x \ E)
      (fun z x => σ*‖h.frozenVectorRate l z v (U z) x‖) ((A^32)⁻¹*H) := by
  let d := f+2+2*(4*n)
  let p := (d+2)*(6*n+7)
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (20:ℝ)),
    eventually_ge_atTop (Real.exp 2 * (8*(2+1+B+1))), Gauge.account W φ m B, Board.modest_count (W:=W) (φ:=φ) (B:=B) m,
    Board.loss_eventually d p n, flexible_discount W φ m B hχ a (Board.order d p)]
    with A hg hB ha hm hprice hdis s w l k v U σ c H u μ hμ η b₀ ε D κ K C o E h θ D₀ p₁ hθ hl hk
      hm' hs hh hv ht he hb hη hp hE hc hcell hbuffer hdata
  have hd : h.FrozenDiscount l (a+Even.offsetDegree χ A) (Board.order d p) u := hdis h hcell hl hk hbuffer
  have hB' : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2 :=
    hB.trans (le_self_pow₀ (by linarith only [s.large] : 1 ≤ A) (by decide))
  exact (recorded_choices_bound p₁ hg hθ hn hB' (ha s) (hm s) hm' hs hh hv (hl.trans_le hk)
    hl.le hf ht he hb hp hE hc hd hdata).mono (hprice hh hη)


end FlatBoard
end Recorded
variable {h : s.Room w}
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
local instance routeGridStagesSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance routeGridStagesBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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
local notation "μ₀" => Measure.restrict (ν₀) (Room.safe h ((level) (i+1)))


/-- Use the unscaled noise response at the first few levels.  At later levels
the earlier empty annulus supplies the tested state. -/
def ChartStages (i : ℕ) (X : Column) (v : Input) (a H : ℝ)
    (t f n : ℕ) (u₀ c : ℝ) (E : Set (ℕ → Ω)) : Prop :=
  ∀ l, ∀ hl : l ∈ b.faces i,
    (s.grid.t (l+1) ≤ A^(f+2+2*(4*n))*s.grid.t 0 ∧
      Capped ((ν₀).restrict (h.safe (s.grid.firstFace (b.grid.atTime (i+1))))) 256 (fun z => a • (b.terminalMotion (i+1) X).response l z)
        (Real.exp (A/25600)*H/s.startTime)) ∨
    (A^(f+2+2*(4*n))*s.grid.t 0 ≤ s.grid.t (l+1) ∧
      b.RecordedTickets ((Finset.mem_Ico.mp hl).2.trans_le (s.flat_shot b.grid (i+1)).bound)
        f n t u₀ c H 1 ((ν₀).restrict (h.safe (s.grid.firstFace (b.grid.atTime (i+1))))) E v (b.earlierJet (i+1) X v a l))

theorem chart_rates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B)
    (hp : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K)
    (hw : FrozenPrepared W φ m B (c+26))
    (hχ : 0 < χ) (t f n : ℕ) (hn : 0 < n) (hf : 1 ≤ f) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {h : s.Room w}
      {θ D₀ : ℝ} (b : FlatBoard h θ D₀),
      θ ≤ 1/5000000000 → A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 → CommonDecision h →
      ∀ {i}, i < b.grid.part.count →
      ∀ {X : Column} {v : Input} {a H u₀ : ℝ} {E : Set (ℕ → Ω)}, 0 ≤ H →
      shortSize s v ≤ A^9*H → b.PanelWide (i+1) X v a H c →
      PanelSurvey h (f+2+2*(4*n)) n u₀ χ c E →
      b.ChartStages i X v a H (t+Even.offsetDegree χ A) f n u₀ c E →
      b.PanelRates i X v a H := by
  obtain ⟨b₀,K₀,C₀,hb₀,hw⟩ := hw
  obtain ⟨r,hr⟩ := grow_plate (W:=W) (φ:=φ) q m K
  let o := f+2+2*(4*n)
  filter_upwards [Gauge.account W φ m B, Board.power_small,
    eventually_ge_atTop (sensorCost q K), terminal_probes (W:=W) (φ:=φ) (B:=B) m hp,
    Room.width_moment (by decide : 0 < 256) W φ m hB, price_uniform_eventually (o+o*r+9+7),
    hw o n, panel_buffer (W:=W) (B:=B) m φ hχ, recorded_prices W φ m B hχ t n hn hf]
    with A ha hsmall hK hp' hwidth hcost hz hbuffer hprice
  intro s w h θ D₀ b hθ hA hg hd i hi X v a H u₀ E hh hv hwide hs hst l hl
  have hp₁ := hp' s
  refine b.panel_fill hwide hl hp₁ (hK.trans (by linarith only [Real.add_one_le_exp A]))
    (ha s) hsmall hs.measurable hs.tail ?_
  have hℓ := (Finset.mem_Ico.mp hl).2
  have hk := (s.flat_shot b.grid (i+1)).bound
  rcases hst l hl with ⟨ht,hu⟩ | ⟨ht,hu⟩
  · exact b.fresh_observation hs hd hl ht hp₁ hg hh hK (hr (hℓ.trans_le hk) ht)
      hv (hwidth _ b.room hA) hu (hcost hh)
  obtain ⟨ε,D,κ,o',hε,hw'⟩ := hz s
  have hv₁ : 1*‖kinetic v.2.1‖ ≤ Real.exp (c*A)*H := by
    rw [one_mul]
    exact (norm_snd_le v.2.1.2).trans
      ((norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans ((norm_snd_le v).trans hwide.1)))
  have he := b.terminal_levels (show i+1 ≤ b.grid.part.count from hi)
  change s.grid.firstFace (b.grid.atTime (i+1)) ≤
    s.grid.firstFace (b.grid.atTime b.grid.part.count) at he
  rw [b.grid.last] at he
  have hguard := hprice b hθ hℓ hk Measure.restrict_le_self zero_lt_one hh hv₁
    ht hε hb₀ le_rfl hw' hs.measurable
    (.of_forall fun z hz j hj => hs.compact z hz j (hj.trans he))
    (fun j hj => hs.cells j (hj.trans_le he)) (hbuffer b hl) hu
  simpa only [one_mul] using hguard

/-- The late part of a return.  The indicator for the initial levels and the
common exceptional event are handled separately by the pricing argument. -/
def ChartHistory (i : ℕ) (X : Column) (v : Input) (a H : ℝ)
    (t f n : ℕ) (u₀ c : ℝ) (E : Set (ℕ → Ω)) : Prop :=
  ∀ l, ∀ hl : l ∈ b.faces i, A^(f+2+2*(4*n))*s.grid.t 0 < s.grid.t (l+1) →
    b.RecordedTickets ((Finset.mem_Ico.mp hl).2.trans_le (s.flat_shot b.grid (i+1)).bound)
      f n t u₀ c H 1 ((ν₀).restrict (h.safe (s.grid.firstFace (b.grid.atTime (i+1))))) E v
      (b.earlierJet (i+1) X v a l)

theorem chart_history_price (setup : SensorSetup W φ m B K u₀)
    (hd : DecisionJets W φ m B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hh : 103 < m.H)
    (hB : 0 < B) (hβ : β ≤ 1/100000000)
    (hθ : 0 < θ) (hθ' : θ ≤ 1/5000000000) (hχ : 0 < χ) (t f n : ℕ) (hn : 0 < n) (hf : 1 ≤ f) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
    {h : s.Room (-A,x,0)} {D₀ : ℝ} (b : FlatBoard h θ D₀),
    |D₀| ≤ A → CommonDecision h → ‖x.2.1‖ ≤ 1 →
    (∀ i ≤ s.grid.firstFace (-β*A), (ν₀).real (h.safe i)ᶜ ≤ Real.exp (-(crudePrice m+2)*A)) →
    (∀ i < b.grid.part.count, 1/(4*A) ≤ |(s.flat_shot b.grid i).denominator h|) →
    ∀ {C H : ℝ} {E : Set (ℕ → Ω)}, Regime C A θ → 0 ≤ H →
      PanelSurvey h (f+2+2*(4*n)) n u₀ χ (frozenExponent q m.H K) E →
      ∀ {X : Column},
      let v := forward (Tangent.Radii.radius A A θ 0) x.2.1 X
      let a := Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X
      ‖v‖ ≤ Real.exp (7*A)*H → shortSize s v ≤ A^9*H →
      ∀ i < b.grid.part.count, (v ≠ 0 → |a| ≤ H ∧
        b.ChartHistory i X v a H (t+Even.offsetDegree χ A) f n u₀ (frozenExponent q m.H K) E) →
      ∀ p : Ends, Capped ((ν₀).restrict (h.safe (s.grid.firstFace (b.grid.atTime (i+1))))) 128
        (b.insertionRow i X p) (Board.reserve A H) := by
  let c := frozenExponent q m.H K
  have hc : 0 ≤ c := frozenExponent_nonneg m K
  have hw : FrozenPrepared W φ m B (max 0 c + 26) := by
    obtain ⟨C,_,hp'⟩ := (frozen_window W φ q.setup.pos B zero_lt_one K
      (add_nonneg (le_max_left 0 c) (by norm_num : (0:ℝ) ≤ 26))).choose_spec
      rfl ((le_max_left _ _).trans setup.width) setup.localized family
    exact ⟨1,K,C,zero_le_one,hp'⟩
  rw [max_eq_right hc] at hw
  obtain ⟨ξ,hξ,hedge⟩ := corner_edge W φ m B hd hβ
  filter_upwards [chart_rates W φ m hB setup.localized hw hχ t f n hn hf,
    panel_opening W φ m hB setup.localized (f+2+2*(4*n)) hθ,
    panel_high W φ m B setup.localized,
    terminal_size W φ m B hnorm (by linarith only [hh]),hedge,
    eventually_ge_atTop (credit m * (16 * coefficient β)),
    eventually_ge_atTop (64*(Reading.pulseCost/β)),
    eventually_ge_atTop ((2*historyExponent m+60+17)/ξ)]
    with A hprice hopen hhigh hsize hedge he hc' hu
  intro s x h D₀ b hD hd' hg hs hden C H E hr hH hsurvey X v a hv hshort i hi hhistory p
  have ha : A ≤ -(-A,x,(0:State)).1 := (neg_neg A).symm.le
  by_cases hv' : v = 0
  · have hn := s.pos
    exact (b.quiet_insertion (X:=X) hv' i p).mono (by unfold Board.reserve;positivity)
  obtain ⟨h₁,h₂⟩ := hhistory hv'
  refine b.panel_jump hd (hd'.jet v) hr hi hH (hsize b hH hg (X:=X) hv h₁ (i+1))
    he hc' hξ hu (hedge b (i+1)) ?_ p
  refine hprice b hθ' ((show A/2 ≤ A by linarith only [s.pos]).trans ha) hg hd' hi hH
    hshort (hhigh b hH hg (X:=X) hv h₁ (i+1)) hsurvey ?_
  intro l hl
  rcases le_or_gt (s.grid.t (l+1)) (A^(f+2+2*(4*n))*s.grid.t 0) with ht|ht
  · exact Or.inl ⟨ht,hopen b ha hD hs hden hg (X:=X) hH hv hshort hi hl ht⟩
  exact Or.inr ⟨ht.le,h₂ l hl ht⟩


variable {f r : ℕ}
def ChartSlices (j : ℕ) (X : Column) (v : Input) (a H : ℝ)
    (r f n : ℕ) (u₀ : ℝ) (E : Set (ℕ → Ω)) : Prop :=
  ∀ l ∈ b.faces j, A^(f+2+2*(4*n))*s.grid.t 0 < s.grid.t (l+1) →
    ∀ i, i < l → b.recorded i → ∀ hi : i+1 < s.grid.k,
      A^f*s.grid.t (i+1) ≤ s.grid.t (l+1) →
      s.grid.t (l+1) ≤ A^(f+2+2*(4*n))*s.grid.t (i+1) →
      let o := Board.order (f+2+2*(4*n)) (((f+2+2*(4*n))+2)*(6*n+7))
      ∃ k, (k = 0 ∨ (level) k ≤ i) ∧
        frozenAhead s i l r o u₀ H 1 ((ν₀).restrict (h.safe ((level) (j+1)))) E (b.earlierMark k X v a (s.full_trial hi)) ∧
        frozenHistory s l r o u₀ H ((ν₀).restrict (h.safe ((level) (j+1)))) E (b.panelMove j k l X a)

theorem chart_slices (hd : DecisionJets W φ m B) (hd' : CommonDecision h)
    (hh : ∀ k, b.PanelWide k X v a H c)
    (hp : b.ChartSlices j X v a H r f n u₀ E) :
    b.ChartHistory j X v a H r f n u₀ c E := by
  intro l hl ht i hi hrec h₁ h₂
  have hℓ := (Finset.mem_Ico.mp hl).2
  have hL := hℓ.trans_le (s.flat_shot b.grid (j+1)).bound
  have hu : i+1 < s.grid.k := lt_of_le_of_lt (Nat.succ_le_of_lt hi) hL
  obtain ⟨k,hk,hk₁,hk₂⟩ := hp l hl ht i hi hrec hu h₁ h₂
  refine ⟨fun z y => b.earlierJet k X v a y z, ?_,
    PanelWide.past b (hh k) hL i _ Measure.restrict_le_self,
    b.panel_stamp hd' hl hi hu hk₁, ?_⟩
  · exact ae_mono (Measure.restrict_mono (Shot.later_safe h hℓ.le) le_rfl)
      (b.terminal_follows hd (hd'.jet v) X a hL.le hk)
  rw [b.panel_move_eq]
  exact hk₂

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

