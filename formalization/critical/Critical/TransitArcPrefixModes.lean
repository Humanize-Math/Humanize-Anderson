import Critical.TransitArcClockAngular
import Critical.TransitArcCellInput
import Critical.TransitArcPrefixShifted
import Critical.TransitArcPrefixTerminal
import Critical.TransitArcSplitContractions
import Critical.TransitArcPrefixMesh

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance prefixArcModesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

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
local notation "τ" => RealAxis.HeatSymbol.time

open Meter.Trace.Growth

variable {C₀ Z₀ θ₁ : ℝ} {d : GridDrop.Rates β C₀ Z₀ θ₁}

structure PrefixModes (v : Gauge W φ m B (scale j)) (p z : Record.Box) (c : ℝ → ℝ)
    (k i : ℕ) (r y K N δ D ξ : ℝ) (d : GridDrop.Rates β C₀ Z₀ θ₁) where
  D₁ : ℝ
  C : ℝ
  ε : ℝ
  E : ℕ → ℝ
  control : Meter.Control D₁ C
  initial_size : 65 ≤ D₁
  initial_budget : 1280001 ≤ K/2
  initial_error : arcFee N ≤ ε
  bands : AngularTests law₀ (v.prefixTable y p z c k i r) (anchor p z k i)
    (Meter.arcWeight N j p z k) N D ξ β
  terminal : N*Meter.primary law₀ (v.prefixSeries y p z c k i r) (τ (-y)) (anchor p z k i) ≤ 256/β →
             Meter.EndMoments law₀ (v.prefixSeries y p z c k i) (τ (-y))
               (trajectory p z k i) r (anchor p z k i) (normalizedDirection N j p z k)
               (Meter.arcWeight N j p z k) ε N
  profiles : let b := v.prefixTable y p z c k i r
              ∀ n < b.n, Meter.Trace.Remainder law₀ (b.d n) (b.t n) (b.t (n+1))
                (b.time n) (b.time (n+1)) (anchor p z k i) (normalizedDirection N j p z k)
                (b.P n) (Meter.arcWeight N j p z k / N) (E n)
  tiles : v.PrefixMoving p z c k i r y (normalizedDirection N j p z k)
    (Meter.arcWeight N j p z k / N) d ∨
    v.PrefixShifted p z c k i r y (normalizedDirection N j p z k)
      (Meter.arcWeight N j p z k / N) d
  box_size : 2*D₁ ≤ K/2
  box_order : D ≤ D₁
  paid : ∑ l ∈ Finset.range (v.grid.firstFace y+1), E l ≤ (K/2)/N*N^(-δ)/4
  error : C*(1+clockHeight K)*ε ≤ (K/2)*(N^(-δ))

theorem PrefixModes.sheet (h : v.PrefixModes p z c k i r y K N δ D₀ ξ d) (g : v.Shot y)
    (hB : 0 < B) (hβ : β ≤ 1) (hy : y ≤ -β*scale j)
    (hroot : RootWindow β M₀ (scale j))
    (hgrid : 1+Real.log (8*(2+1+B+1))/2 ≤ β*scale j/4)
    (hclock : ClockWindow β D₀ (K/2) δ ξ M₀ N)
    (hang : AngularWindow β D₀ K N ξ)
    (hcells : MovingWindow m φ B (scale j) d) (hδ' : δ ≤ 1)
    (e : Ends β M₀ j p z) (w : Window M₀ T (scale j))
    (hT : 0 < T) (hs' : 1/Real.sqrt (scale j) ≤ β/2048)
    (hc : ∃ H : ℝ≥0, LipschitzWith H c)
    (hlevel : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      MeanPath.Interior (v.sample (curve j p z (t,c t))) P R 0)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (hp : v.Pulses p z c k i r)
    (hq' : let b := v.physicalTable p z c k i r
          let l := v.grid.firstFace y
          v.prefixPulse y p z c k i r =ᵐ[law₀]
            Meter.changeScreen (b.d l) (b.t l) (τ (-y)) (anchor p z k i) (b.P l))
    (hA : Meter.Trace.Near A) (ha' : A = Meter.Trace.nearby.choose)
    (hsq : v.SquareWindow T N) (hmk : v.MarkWindow T N J)
    (hsp : cellMassSpeed (scale j) N J (Meter.arcWeight N j p z k/N)
      (physicalLine j p z c k i) r)
    (hfirst : FirstWindow B M₀ (scale j)) (hf : ReadyMesh β M₀ (K/2) A N δ)
    (hk : Ample (K/2)) (hl : N ≤ scale j) (hu : scale j ≤ 2*N)
    (hδ : 0 ≤ δ) (hD : 0 < D₀) (hD' : D₀ ≤ (K/2)/4)
    (hw : 0 < Meter.arcWeight N j p z k)
    (hm : ‖matrix p z (segmentAt k i r) - anchor p z k i‖ ≤ ((scale j)^4)⁻¹)
    (hd' : v.Line (physicalLine j p z c k i) r (lineSlope j p z k i r)) :
    Nonempty (v.PrefixSheet p z c k i r y K N δ D₀ ξ) := by
  let S := v.prefixTable y p z c k i r
  let a := anchor p z k i
  let L := normalizedDirection N j p z k
  let Z := Meter.arcWeight N j p z k
  have hs : 1/Real.sqrt (scale j) ≤ β/1024 :=
    hs'.trans (by linarith only [q.beta])
  have hd := fun t ht => (hlevel t ht).1
  have hn := hf.fine.positive
  have hv := prefix_valid g e w hT hs hc hd hi hr
  obtain ⟨_,h₀⟩ := v.grid_frames (Nat.zero_le _) e w hT hs hc hd hi hr
  have hv₀ := v.table_valid e w hT hs hc hd hi hr
  have hlarge : K/2 ≤ clockHeight K := le_max_left _ _
  have herr : h.ε ≤ N^(-δ) := by
    have h₃ : 0 < K/2 := by linarith only [hk.long]
    have h₂ : K/2 ≤ h.C*(1+(clockHeight K)) :=
      (show K/2 ≤ 1+(clockHeight K) by linarith only [hlarge]).trans
        (le_mul_of_one_le_left (by linarith only [hlarge,hk.long]) h.control.large)
    apply le_of_mul_le_mul_left _ (h₃.trans_le h₂)
    exact h.error.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))
  have htiny := herr.trans (Real.rpow_le_one_of_one_le_of_nonpos hf.fine.large (neg_nonpos.mpr hδ))
  have hinit : NaturalFirst j p z c k i r N h.D₁ h.ε (K/2) J :=
    ⟨h.initial_size,h.initial_budget,htiny,h.initial_error,hsp⟩
  have hin := hinit.preamble e w hs hd hsq hmk hfirst hi hr hf.fine.large hl hu hw hd' h₀
    (hv₀.marked _ (Nat.zero_le _)) (hp _ (Nat.zero_le _))
  have hq := hin.close hn hw hr hm hd' h₀ (hv₀.marked _ (Nat.zero_le _)) (hp _ (Nat.zero_le _))
  have hg : Geometry S a L N (net β M₀/N) := hf.fine.at_prefix e hi hl g
  have ha : ‖a‖ ≤ Meter.radius := by
    have hh := Metric.mem_closedBall.mp hq.model.2
    rwa [dist_zero_right] at hh
  have he : ‖a‖ ≤ net β M₀/N := (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hg.size
  obtain ⟨h₁,h₂,h₃⟩ := hf.rate hA hk ha he hg.direction
  have hx : 1 ≤ K/2 := by linarith only [hk.long]
  have hw' : S.time S.n - S.time 0 ≤ (K/2)*N := by
    apply (prefix_duration g p z c k i r).trans
    exact (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ)≤3)).trans
      ((le_of_eq (show 3*(2*N)=6*N by ring)).trans (mul_le_mul_of_nonneg_right hk.long hn.le))
  have hstart : 2/(K/2) ≤ N*(S.data law₀ a L Z N).b 0 := by
    simp only [S,Meter.Table.data,prefixTable,Meter.Table.stop,if_pos (Nat.zero_le _)]
    apply le_trans _ hq.model.1.1
    rw [div_le_div_iff₀ (zero_lt_one.trans_le hx) h.control.positive,one_mul]
    exact h.box_size
  have hstart' : |N*(S.data law₀ a L Z N).v 0| ≤ K/2 := by
    simp only [S,Meter.Table.data,prefixTable,Meter.Table.stop,if_pos (Nat.zero_le _)]
    exact hq.size
  let E := posted S law₀ a L Z N A h.E
  have hconnect : ∀ l < S.n,
      Meter.Contractions law₀ (S.d l) (S.t l) (S.t (l+1)) a L (S.P l) (Z/N) (S.duration l)
        (E l) := by
    intro l hl'
    obtain ⟨_,hs'⟩ := hv.start l hl'.le
    obtain ⟨_,ht⟩ := hv.stop l hl'
    exact (h.profiles l hl').bound hs'.origin ht (hv.marked l hl'.le)
      (hv.order (Nat.le_succ l)) ((Meter.Trace.radius_order (hv.order hl')).trans hg.edge)
        ha hA
  obtain ⟨hb,he'⟩ := Meter.Table.split_contractions
    (b:=v.physicalTable p z c k i r) (i:=v.grid.firstFace y) (u:=y) (t:=τ (-y))
    (Q:=v.prefixPulse y p z c k i r) (μ:=law₀) (a:=a) (L:=L) (W:=Z) (N:=N) (E:=E)
    hconnect
  have htiles : ∃ F G : ℕ → ℝ, Meter.Table.Intervals S law₀ a L Z N E F G ∧
      ∑ n ∈ Finset.range S.n, balance h.E F G n ≤ (K/2)/N*N^(-δ)/2 := by
    rcases h.tiles with hv | hv
    · obtain ⟨F,G,hcharges,hpaid⟩ := hv.close hcells g e w hT hs hlevel hi hr
        hf.fine.large hl hk.long hδ' h.paid
      exact ⟨F,G,hcharges.intervals g e w hT hs hc hd hi hr hp rfl hq' he' hb,hpaid⟩
    exact hv.close hcells g e w hT hs' hc hlevel hi hr hp hg.direction hf.fine.large hl
      hk.long hδ' h.paid hq' he' hb
  obtain ⟨F,G,hj,hpaid⟩ := htiles
  have hmass : |N*(couplingAt j p z (segmentAt k i r))^2-N*(S.data law₀ a L Z N).b 0| ≤ β/1000 := by
    simp only [S,Meter.Table.data,prefixTable,Meter.Table.stop,if_pos (Nat.zero_le _)]
    exact hq.mass.trans (herr.trans hclock.small)
  have ht := Ioo_subset_Icc_self hr
  have hlow : 2 ≤ N*(couplingAt j p z (segmentAt k i r))^2 :=
    (first_range hn hl hu (hd'.domain _ ht)).2.1
  have hbds := clock_bounds hv hg h.profiles hj hf.wire hclock.wire hpaid hclock.fees
    (prefix_clock (v:=v) hB hy hgrid p z c k i r) q.beta hβ hl hu hlow
    (hroot.upper q.beta hβ e (segment_mem hi ht)) hmass
  obtain ⟨hband⟩ := h.bands.bands hang q.beta hn htiny
    (prefix_time (v:=v) hy p z c k i r) (prefix_safe g e w hT hs hd hi hr)
  obtain ⟨hsec⟩ := hband.sector q.beta hβ hclock herr he hbds
  have hstop : N*(S.data law₀ a L Z N).b S.n ≤ (K/2)/4 := by
    have hh : 0 ≤ Meter.firstCost D₀ N ξ a := by unfold Meter.firstCost; positivity
    exact ((le_add_of_nonneg_right hh).trans hsec.upper).trans hD'
  have hh : Meter.Trace.Growth.Cap S law₀ a L Z N (K/2) (net β M₀/N) A
      (N^(-δ)) h.E F G :=
    ⟨hA,hv,hg,h.profiles,hpaid,hf.width,hx,hf.large,hf.wire,ha,h₁,h₂,h₃,hw',
      hstart,hstop,hstart'⟩
  have hwin := hh.window hj
  have hacc : Meter.Trace.Growth.Account S law₀ a L Z N (K/2) (net β M₀/N) A (N^(-δ)) h.E F G :=
    ⟨hA,hv,hg,hwin,h.profiles,hpaid,Real.rpow_le_one_of_one_le_of_nonpos hf.fine.large
      (neg_nonpos.mpr hδ)⟩
  have hv₁ := (hacc.end_velocity hj).trans (show Meter.Trace.Growth.cap A (K/2) ≤ (clockHeight K) by
    rw [ha']
    exact le_max_right _ _)
  have hfinal := hbds.2
  simp only [Meter.Table.data,prefixTable,Meter.Table.stop,if_neg (Nat.not_succ_le_self _)] at hfinal
  have ht := prefix_terminal hsec (h.terminal hfinal) hD h.box_order hn (hx.trans hlarge)
    (hinit.margin hf.fine.large hl hm) hv₁
  exact ⟨⟨h.D₁,h.C,h.ε,(clockHeight K),E,F,G,h.control,hin.increase hlarge,hsec,ht,hj,
    hwin,hacc.total hj hf.fine.price,h.error⟩⟩

end Gauge
end Critical.Shield.Method.Vary
