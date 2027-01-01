COQC ?= coqc
COQFLAGS ?= -Q . ""

SRCS := \
	ListLengths.v \
	TwoSidedBlackboard.v \
	UnifiedReversibleBoard.v \
	ReversiblePilot.v \
	ReversibleMemory.v \
	UnifiedPilotState.v \
	PilotCESK.v \
	ReversibleSearch.v \
	ReversibleBVE.v ReversibleSubstExt.v

VOS := $(SRCS:.v=.vo)

.PHONY: all check clean

all: $(VOS)

ListLengths.vo: ListLengths.v
	$(COQC) $(COQFLAGS) $<

TwoSidedBlackboard.vo: TwoSidedBlackboard.v ListLengths.vo
	$(COQC) $(COQFLAGS) $<

UnifiedReversibleBoard.vo: UnifiedReversibleBoard.v TwoSidedBlackboard.vo
	$(COQC) $(COQFLAGS) $<

ReversiblePilot.vo: ReversiblePilot.v UnifiedReversibleBoard.vo ReversibleMemory.vo
	$(COQC) $(COQFLAGS) $<

ReversibleMemory.vo: ReversibleMemory.v ListLengths.vo
	$(COQC) $(COQFLAGS) $<

UnifiedPilotState.vo: UnifiedPilotState.v TwoSidedBlackboard.vo ReversibleMemory.vo
	$(COQC) $(COQFLAGS) $<

PilotCESK.vo: PilotCESK.v TwoSidedBlackboard.vo ReversibleMemory.vo UnifiedPilotState.vo
	$(COQC) $(COQFLAGS) $<

ReversibleSearch.vo: ReversibleSearch.v TwoSidedBlackboard.vo
	$(COQC) $(COQFLAGS) $<

ReversibleBVE.vo: ReversibleBVE.v TwoSidedBlackboard.vo
	$(COQC) $(COQFLAGS) $<

# CI from the repository root: make -C spec/reversible check
.PHONY: check-sources
check-sources:
	python3 check_proofs.py *.v oracle/Extract.v

check: check-sources all
	@echo "Reversible proofs checked."

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux .lia.cache .nia.cache

# Extract into Cargo's disposable build directory, never the proof sources.
ORACLE := ../../target/reversible-oracle
.PHONY: correspondence
correspondence: check
	mkdir -p $(ORACLE)
	cp oracle/Extract.v oracle/driver.ml $(ORACLE)/
	cd $(ORACLE) && $(COQC) -Q ../../spec/reversible "" Extract.v
	cd $(ORACLE) && ocamlopt -o oracle $$(ocamldep -sort *.mli *.ml)
	cd ../.. && cargo test --lib reversible::correspondence:: -- --ignored --nocapture

ReversibleSubstExt.vo: ReversibleSubstExt.v ListLengths.vo
	$(COQC) $(COQFLAGS) $<

check: assumptions
.PHONY: assumptions
assumptions: ReversibleSubstExt.vo
	mkdir -p $(ORACLE)
	cp oracle/Assumptions.v $(ORACLE)/
	cd $(ORACLE) && $(COQC) -Q ../../spec/reversible "" Assumptions.v > assumptions.log
	test "$$(grep -cx 'Closed under the global context' $(ORACLE)/assumptions.log)" = 11
